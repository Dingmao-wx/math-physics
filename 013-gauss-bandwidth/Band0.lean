import Check
namespace Rect.Cert

set_option maxHeartbeats 700000 in
theorem band0 : verify false ⟨0,2*base⟩ ⟨0*base,1*base⟩ 16 = true := by
  decide +kernel

end Rect.Cert

