import Rectangular
import Link
import Band0
import Band1
import Band2
import Band34
import Band56
import Band7
import Band8

namespace Rect
open Cert

theorem shapeProof : Shape := by
  intro b x hb hx
  rcases le_total 2 (coord b x) with h|h
  · exact far hb hx h
  have p := mul_pos hb hx.1
  by_cases u0 : b*x ≤ 1
  · exact strip 0 band0 (by decide) hb hx h (by norm_num <;> linarith) (by norm_num <;> linarith)
  by_cases u1 : b*x ≤ 2
  · exact strip 1 band1 (by decide) hb hx h (by norm_num <;> linarith) (by norm_num <;> linarith)
  by_cases u2 : b*x ≤ 3
  · exact strip 2 band2 (by decide) hb hx h (by norm_num <;> linarith) (by norm_num <;> linarith)
  by_cases u3 : b*x ≤ 4
  · exact strip 3 band3 (by decide) hb hx h (by norm_num <;> linarith) (by norm_num <;> linarith)
  by_cases u4 : b*x ≤ 5
  · exact strip 4 band4 (by decide) hb hx h (by norm_num <;> linarith) (by norm_num <;> linarith)
  by_cases u5 : b*x ≤ 6
  · exact strip 5 band5 (by decide) hb hx h (by norm_num <;> linarith) (by norm_num <;> linarith)
  by_cases u6 : b*x ≤ 7
  · exact strip 6 band6 (by decide) hb hx h (by norm_num <;> linarith) (by norm_num <;> linarith)
  by_cases u7 : b*x ≤ 8
  · exact strip 7 band7 (by decide) hb hx h (by norm_num <;> linarith) (by norm_num <;> linarith)
  apply verifyOK hb hx (dValid hb hx h) _ band8
  change 8 ≤ b*x
  linarith

theorem upperBound {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∃ A B C E : ℝ × ℝ, ∀ z, IsLocalMax (gauss a t) z →
      z = A ∨ z = B ∨ z = C ∨ z = E :=
  upperFromShape shapeProof ha ht

theorem sharpBound :
    ∃ x y u v : ℝ, 0 < x ∧ 0 < y ∧ 0 < u ∧ v < 0 ∧
      Peak (gauss 2 (1/2)) (x,u) ∧ Peak (gauss 2 (1/2)) (-x,u) ∧
      Peak (gauss 2 (1/2)) (y,v) ∧ Peak (gauss 2 (1/2)) (-y,v) :=
  sharpFromShape shapeProof

theorem isolated {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {z : ℝ × ℝ}
    (hm : IsLocalMax (gauss a t) z) : Peak (gauss a t) z :=
  isolate shapeProof ha ht hm

#print axioms shapeProof
#print axioms upperBound
#print axioms sharpBound
#print axioms isolated
end Rect
