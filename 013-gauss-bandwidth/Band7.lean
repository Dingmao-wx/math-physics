import Check
namespace Rect.Cert

set_option maxHeartbeats 700000 in
theorem band7 : verify false ⟨0,2*base⟩ ⟨7*base,8*base⟩ 16 = true := by
  decide +kernel

end Rect.Cert
