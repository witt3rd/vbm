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
-- A successful --push of a validated pin is not a no-op, yet runs no checks here.
-- Keep the original model intact: none denotes this additional path, some the old ones.
namespace Expanded
abbrev Path := Option Origin
def cases6 : List Path := paths.map some ++ [none]

theorem coverage6 (x : Path) : x ∈ cases6 := by
  cases x with
  | none => decide
  | some x => cases x <;> decide

def observed : Path → Marker × Bool
  | none => (.absent, false)
  | some x => withNoOp x

def fresh : Path → Bool
  | none => false
  | some x => ranForFinalCandidate x

theorem regression : check cases6 observed fresh = some (some freshScoped, none) := by decide

theorem impossible6 : ¬ ∃ q, ExactOn cases6 observed fresh q :=
  conflict_excludes_reader (check_failure regression)

-- Proposed extra evidence: did this invocation use a previously validated pin?
def proposed (x : Path) := (observed x, x.isNone)

theorem exact6 (x : Path) :
    (decide ((proposed x).1.1 = Marker.absent) && !(proposed x).1.2 && !(proposed x).2) = fresh x := by
  cases x with
  | none => decide
  | some x => cases x <;> decide

#eval check cases6 observed fresh
#eval check cases6 proposed fresh
end Expanded
end LandingEvidence
end
