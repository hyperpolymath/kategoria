-- SPDX-License-Identifier: CC-BY-SA-4.0
||| The L10 wall inside Idris 2: univalence at Bool, taken as an argument,
||| is contradictory, because matching on `Refl` gives uniqueness of
||| identity proofs. No escape hatch is used; the module is total.
module Level10_Wall

%default total

||| Transport along a type equality.
public export
coe : a = b -> a -> b
coe Refl x = x

||| Uniqueness of identity proofs: what Idris 2's matching on Refl gives.
public export
uip : (p, q : a = b) -> p = q
uip Refl Refl = Refl

public export
trueNotFalse : True = False -> Void
trueNotFalse Refl impossible

notNot : (x : Bool) -> not (not x) = x
notNot True = Refl
notNot False = Refl

||| With UIP, transport along any loop is the identity.
public export
coeId : (p : a = a) -> (x : a) -> coe p x = x
coeId p x = cong (\q => coe q x) (uip p Refl)

||| `ua` turns the self-inverse map `not` into a proof of Bool = Bool,
||| and `uaBeta` says transport along it computes as `not`.
||| Both are consequences of univalence. Together they give Void.
public export
wall : (ua : (f : Bool -> Bool) -> ((x : Bool) -> f (f x) = x) -> Bool = Bool)
    -> (uaBeta : (f : Bool -> Bool) -> (inv : (x : Bool) -> f (f x) = x)
              -> (x : Bool) -> coe (ua f inv) x = f x)
    -> Void
wall ua uaBeta =
  trueNotFalse (trans (sym (coeId (ua Prelude.not notNot) True))
                      (uaBeta Prelude.not notNot True))
