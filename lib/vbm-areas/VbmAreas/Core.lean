module

/-! # vbm-areas: the skeleton (S0)

which declared areas a change touches, where areas overlap, and when a landing's verdict can be reused: the pure selection logic of a landing, specified and proved. This file is the module root; the specification (`docs/spec.md`) is written first, and the first real definitions land in S1. -/
namespace VbmAreas

@[expose] public section

/-- The library's name, as the registry and the scorecard spell it. -/
def libraryName : String := "vbm-areas"

end

end VbmAreas
