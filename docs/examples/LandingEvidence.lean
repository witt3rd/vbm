module
public import Correspondence.Finite
public meta import Correspondence.Finite

@[expose] public section
namespace LandingEvidence
open Correspondence

/-- Successful invocations only. Origin describes the final path, not earlier attempts. -/
inductive Origin where
  | freshScoped | freshFull | alreadyPresent | inert | reused
  deriving DecidableEq, Repr

open Origin
def paths := [freshScoped, freshFull, alreadyPresent, inert, reused]

theorem coverage (x : Origin) : x ∈ paths := by cases x <;> decide

-- result=landed and exit=0 are constant. Model the optional validation field.
inductive Marker where
  | absent | inertSkip | reuse
  deriving DecidableEq

def marker : Origin → Marker
  | inert => .inertSkip
  | reused => .reuse
  | _ => .absent

def ranForFinalCandidate : Origin → Bool
  | freshScoped | freshFull => true
  | _ => false

def fullSuite (x : Origin) := decide (x = freshFull)

theorem collision : check paths marker ranForFinalCandidate = some (freshScoped, alreadyPresent) := by decide

theorem impossible : ¬ ∃ q, ExactOn paths marker ranForFinalCandidate q :=
  conflict_excludes_reader (check_failure collision)

-- Proposal only: record whether the push was a no-op.
def withNoOp (x : Origin) := (marker x, decide (x = alreadyPresent))

theorem repaired : check paths withNoOp ranForFinalCandidate = none := by decide

theorem concreteReader (x : Origin) :
    (decide ((withNoOp x).1 = Marker.absent) && !(withNoOp x).2) = ranForFinalCandidate x := by
  cases x <;> decide

theorem stillLimited : check paths withNoOp fullSuite = some (freshScoped, freshFull) := by decide

#eval check paths marker ranForFinalCandidate
#eval check paths withNoOp ranForFinalCandidate
#eval check paths withNoOp fullSuite
end LandingEvidence
end
