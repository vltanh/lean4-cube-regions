module

public import Std

/-! Integer evidence for the centred four-cube configuration. Coordinates of a
point are homogeneous, with the positive denominator stored last. A circuit is
a list of oriented half-space indices paired with positive integer weights. -/

@[expose] public section

namespace CubeRegions.Four.Certificate

structure Sample where
  x : Int
  y : Int
  z : Int
  den : Int
  deriving Inhabited

structure Row where
  x : Int
  y : Int
  z : Int
  offset : Int
  deriving Inhabited, BEq

abbrev Circuit := List (Nat × Nat)

inductive Patch where
  | empty (circuit : Nat)
  | occupied (label : Nat) (sample : Sample)
  deriving Inhabited

def Patch.label : Patch → Nat
  | .empty _ => 0
  | .occupied k _ => k

structure Cut where
  left : Nat
  right : Nat
  circuit : Nat
  deriving Inhabited

structure Join where
  left : Nat
  right : Nat
  sample : Sample
  deriving Inhabited

structure MaskData where
  patches : Array Patch
  cuts : List Cut
  joins : List Join
  /-- Patch indices, one root per label, in global label order. -/
  roots : Array Nat
  deriving Inhabited

end CubeRegions.Four.Certificate
