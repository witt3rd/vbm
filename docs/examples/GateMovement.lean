module
public import VbmAreas.Reuse

@[expose] public section
open VbmAreas
namespace GateMovement

def movement : List Change := [{status := .modified, path := ".land/areas.json"}]

theorem full (cfg : Config) : (cfg.decide movement false).full = true := by
  have gate : Glob.under ".land" ".land/areas.json" = true := by decide
  simp [Config.decide, movement, Change.split, Config.gate, gate]

theorem noCarry (cfg : Config) (mine : Decision) (passed : List String) (area : String) :
    Reuse.stands mine (cfg.decide movement false) passed area = false := by
  simp [Reuse.stands, full]

end GateMovement
end
