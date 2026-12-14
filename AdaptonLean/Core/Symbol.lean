/-
A symbol's level: SipHash-1-3 (both keys zero) over its printed form, packed as Fumola's `geometric_pack`, exactly as
Fumola, adapton-rs and adapton-ml compute it, so a symbol here has the level the same symbol has there. Levels decide
the shapes of level trees and where chunks are cut.

The engine uses it for three expressions: `symLevel` (`Sym.level`), and the primitives `hashBit` (a hash trie's path)
and `symLt` (`Sym.mlCompare`, adapton-ml's order of symbols, for a hash trie's leaves). Nothing else needs to read it.
-/
import AdaptonLean.Core.Syntax

namespace Adapton

private def rotl (x : UInt64) (b : UInt64) : UInt64 := (x <<< b) ||| (x >>> (64 - b))

private def sipRound (v : UInt64 × UInt64 × UInt64 × UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let (v0, v1, v2, v3) := v
  let v0 := v0 + v1; let v1 := rotl v1 13; let v1 := v1 ^^^ v0; let v0 := rotl v0 32
  let v2 := v2 + v3; let v3 := rotl v3 16; let v3 := v3 ^^^ v2
  let v0 := v0 + v3; let v3 := rotl v3 21; let v3 := v3 ^^^ v0
  let v2 := v2 + v1; let v1 := rotl v1 17; let v1 := v1 ^^^ v2; let v2 := rotl v2 32
  (v0, v1, v2, v3)

private def compress (v : UInt64 × UInt64 × UInt64 × UInt64) (m : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let (v0, v1, v2, v3) := v
  let (v0, v1, v2, v3) := sipRound (v0, v1, v2, v3 ^^^ m)
  (v0 ^^^ m, v1, v2, v3)

/-- A little-endian word from up to 8 bytes. -/
private def word (bs : List UInt8) : UInt64 :=
  (bs.zip (List.range bs.length)).foldl (fun acc (b, i) => acc ||| (b.toUInt64 <<< (8 * i).toUInt64)) 0

def sipHash13 (s : String) : UInt64 :=
  let bytes := s.toUTF8.toList
  let len := bytes.length
  let rec blocks (fuel : Nat) (bs : List UInt8) (v : UInt64 × UInt64 × UInt64 × UInt64) :
      UInt64 × UInt64 × UInt64 × UInt64 × List UInt8 :=
    match fuel with
    | 0 => (v.1, v.2.1, v.2.2.1, v.2.2.2, bs)
    | f + 1 => if bs.length < 8 then (v.1, v.2.1, v.2.2.1, v.2.2.2, bs) else blocks f (bs.drop 8) (compress v (word (bs.take 8)))
  let (v0, v1, v2, v3, rest) := blocks (len / 8 + 1) bytes
    (0x736f6d6570736575, 0x646f72616e646f6d, 0x6c7967656e657261, 0x7465646279746573)
  let last := word rest ||| ((len % 256).toUInt64 <<< 56)
  let (v0, v1, v2, v3) := compress (v0, v1, v2, v3) last
  let v2 := v2 ^^^ 0xff
  let (v0, v1, v2, v3) := sipRound (sipRound (sipRound (v0, v1, v2, v3)))
  v0 ^^^ v1 ^^^ v2 ^^^ v3

/-- One whole level in a level's units. -/
def levelUnit : Nat := 262144

/-- Fumola's `geometric_pack`: four 16-bit fields of the hash, each's trailing zeros a sample, six bits apart. -/
def geometricPack (h : UInt64) : Nat :=
  (List.range 4).foldl (fun out i =>
    let chunk := ((h >>> (i * 16).toUInt64) &&& 0xFFFF).toNat
    let tz := if chunk == 0 then 16 else ((List.range 16).find? (fun b => chunk.testBit b)).getD 16
    out ||| (tz <<< (i * 6))) 0

def Sym.level (s : Sym) : Nat := geometricPack (sipHash13 s.print)

/-- The hash as adapton-ml keeps it: OCaml's 63-bit int (`Int64.to_int`, the top bit dropped), signed. -/
def Sym.h63 (s : Sym) : Int :=
  let h : Nat := (sipHash13 s.print).toNat % (2 ^ 63)
  if h ≥ 2 ^ 62 then (h : Int) - (2 ^ 63 : Int) else (h : Int)

private def Sym.kindRank : Sym → Nat
  | .nat _ => 0 | .text _ => 1 | .call _ _ => 2 | .tag _ _ => 3

/-- adapton-ml's `Symbol.compare`: by hash, then by structure (an order for a hash trie's leaves). -/
def Sym.mlCompare : Sym → Sym → Ordering
  | a, b =>
    match compare a.h63 b.h63 with
    | .eq => match a, b with
      | .nat x, .nat y => compare x y
      | .text x, .text y => compare x y
      | .call f x, .call g y | .tag f x, .tag g y => match Sym.mlCompare f g with
        | .eq => Sym.mlCompare x y
        | c => c
      | a, b => compare a.kindRank b.kindRank
    | c => c

end Adapton
