import Check
namespace Rect.Cert

set_option maxHeartbeats 700000 in
theorem band2 : verify false ⟨0,2*base⟩ ⟨2*base,3*base⟩ 16 = true := by
  decide +kernel

end Rect.Cert

