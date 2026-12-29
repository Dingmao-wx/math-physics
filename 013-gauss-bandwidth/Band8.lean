import Check
namespace Rect.Cert

set_option maxHeartbeats 700000 in
theorem band8 : verify true ⟨0,2*base⟩ ⟨8*base,9*base⟩ 16 = true := by
  decide +kernel

end Rect.Cert

