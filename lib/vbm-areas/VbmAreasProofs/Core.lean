module

public import VbmAreas.Core
/-! # The skeleton's one claim, proved, with its witness -/
namespace VbmAreas

@[expose] public section

/-- The library has a name. -/
theorem libraryName_nonempty : libraryName ≠ "" := by decide

-- Non-vacuity witness: the name is the repository's.
example : libraryName = "vbm-areas" := rfl

end

end VbmAreas
