import AlmanacDefs
import NativeBound

namespace Proof8Almanac

theorem lower_46135 : Almanac.LowerBoundAt 8 46135 := by
  intro w h
  apply CoverToChains.Concrete.Replay.lower_46135 w
  intro p hp hn
  obtain ⟨u, v, he⟩ := h p hn hp
  exact ⟨u, v, he.symm⟩

end Proof8Almanac
