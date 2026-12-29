import Check
namespace Rect.Cert

set_option maxHeartbeats 700000 in
theorem band3 : verify false ⟨0,2*base⟩ ⟨3*base,4*base⟩ 16 = true := by
  decide +kernel

set_option maxHeartbeats 700000 in
theorem band4 : verify false ⟨0,2*base⟩ ⟨4*base,5*base⟩ 16 = true := by
  decide +kernel

end Rect.Cert
