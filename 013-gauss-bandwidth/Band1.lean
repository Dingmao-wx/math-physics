import Check
namespace Rect.Cert

set_option maxHeartbeats 700000 in
theorem band1 : verify false ⟨0,2*base⟩ ⟨1*base,2*base⟩ 16 = true := by
  decide +kernel

end Rect.Cert

