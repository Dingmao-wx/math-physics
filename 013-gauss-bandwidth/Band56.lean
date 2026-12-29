import Check
namespace Rect.Cert

set_option maxHeartbeats 700000 in
theorem band5 : verify false ⟨0,2*base⟩ ⟨5*base,6*base⟩ 16 = true := by
  decide +kernel

set_option maxHeartbeats 700000 in
theorem band6 : verify false ⟨0,2*base⟩ ⟨6*base,7*base⟩ 16 = true := by
  decide +kernel

end Rect.Cert
