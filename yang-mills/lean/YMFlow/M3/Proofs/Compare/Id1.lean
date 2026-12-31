module

public import YMFlow.M3.Proofs.Compare.Pis

/-!
# l.compare: the pairing identity of Step 1 over the slots

For a covariant vector `u` on the fine links with `𝒟∘*u = 0` and `Ĩ*u = 0` and the identity `𝒢∘𝒦β = Π(β - Ĩβ)` on the fine
links, `Π = I - 𝒟∘𝒟∘⁺`: the pairing over the cell of `u` with `𝒢∘𝒦β` is the pairing of `u` with `β` (`cs_core`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ} {X : Lie N}

theorem cs_sub (hb : 0 < b) {u v v' : Vx N} (hv : Vg (wJ b) v) (hv' : Vg (wJ b) v') :
    cs b u (fun x => v x - v' x) = cs b u v - cs b u v' := by
  unfold cs
  rw [← Summable.tsum_sub (sm_vd_vg (isWt_J hb) (vd_cut hb u) hv).summable
    (sm_vd_vg (isWt_J hb) (vd_cut hb u) hv').summable]
  exact tsum_congr fun x => mul_sub _ _ _

theorem av_sub (hb : 0 < b) {A : Mx N} {v v' : Vx N} (hA : ED b A) (hv : Vg (wJ b) v) (hv' : Vg (wJ b) v') :
    av A (fun x => v x - v' x) = fun x => av A v x - av A v' x := by
  funext x
  unfold av
  rw [← Summable.tsum_sub (sm_row hb hA hv x).summable (sm_row hb hA hv' x).summable]
  exact tsum_congr fun y => mul_sub _ _ _

theorem av_msub (hb : 0 < b) {A B : Mx N} {v : Vx N} (hA : ED b A) (hB : ED b B) (hv : Vg (wJ b) v) :
    av (fun x z => A x z - B x z) v = fun x => av A v x - av B v x := by
  funext x
  unfold av
  rw [← Summable.tsum_sub (sm_row hb hA hv x).summable (sm_row hb hB hv x).summable]
  exact tsum_congr fun y => sub_mul _ _ _

theorem vg_sub {u v : Vx N} (hu : Vg (wJ b) u) (hv : Vg (wJ b) v) : Vg (wJ b) fun x => u x - v x := by
  obtain ⟨K, C, hC, h⟩ := hu
  obtain ⟨K', C', hC', h'⟩ := hv
  refine ⟨K + K', C + C', by positivity, fun x => ?_⟩
  have w1 : 1 ≤ wJ b x := wS_one_le _ _
  have a1 : wJ b x ^ K ≤ wJ b x ^ (K + K') := pow_le_pow_right₀ w1 (by omega)
  have a2 : wJ b x ^ K' ≤ wJ b x ^ (K + K') := pow_le_pow_right₀ w1 (by omega)
  calc n3 (u x - v x) ≤ n3 (u x) + n3 (v x) := n3_sub_le _ _
    _ ≤ C * wJ b x ^ K + C' * wJ b x ^ K' := add_le_add (h x) (h' x)
    _ ≤ C * wJ b x ^ (K + K') + C' * wJ b x ^ (K + K') :=
        add_le_add (mul_le_mul_of_nonneg_left a1 hC) (mul_le_mul_of_nonneg_left a2 hC')
    _ = (C + C') * wJ b x ^ (K + K') := by ring

theorem cv1_sub {u v : Vx N} (hu : Cv1 X b u) (hv : Cv1 X b v) : Cv1 X b fun x => u x - v x := by
  intro w s α
  have h1 := hu w s α
  have h2 := hv w s α
  dsimp only at h1 h2 ⊢
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun β _ => (mul_sub _ _ _).symm

theorem cs_zero (u : Vx N) : cs b (fun _ => 0) u = 0 := by
  unfold cs cut
  simp

/-- **The core of Step 1.** -/
theorem cs_core (hb : 0 < b) {u β : Vx N} {Go Kj P One D Dp It : Mx N}
    (h1 : av Go (av Kj β) = av P (fun x => β x - av It β x)) (hP : P = fun x z => One x z - mm D Dp x z)
    (hOne : ∀ w : Vx N, ∀ x, (∃ e, jf e = x.1) → av One w x = w x)
    (hu0 : ∀ x, (¬∃ e, jf e = x.1) → u x = 0) (hDu : av (tp D) u = fun _ => 0) (hIu : av (tp It) u = fun _ => 0)
    (cD : Cv2 X b D) (cDp : Cv2 X b Dp) (cI : Cv2 X b It) (eOne : ED b One) (eD : ED b D) (eDp : ED b Dp)
    (eI : ED b It) (cu : Cv1 X b u) (cβ : Cv1 X b β) (gu : Vg (wJ b) u) (gβ : Vg (wJ b) β) :
    cs b u (av Go (av Kj β)) = cs b u β := by
  set w : Vx N := fun x => β x - av It β x
  have gIβ := vg_av hb eI gβ
  have gw : Vg (wJ b) w := vg_sub gβ gIβ
  have cw : Cv1 X b w := cv1_sub cβ (cv1_av hb cI eI cβ gβ)
  have gDp := vg_av hb eDp gw
  have gOne : Vg (wJ b) (av One w) := vg_av hb eOne gw
  have e1 : av P w = fun x => av One w x - av D (av Dp w) x := by
    rw [hP, av_msub hb eOne (ED.mm hb eD eDp) gw, av_mm hb eD eDp gw]
  have e2 : cs b u (av One w) = cs b u w := by
    unfold cs
    refine tsum_congr fun x => ?_
    by_cases h : ∃ e, jf e = x.1
    · rw [hOne w x h]
    · simp only [cut, hu0 x h, ite_self, zero_mul]
  have e3 : cs b u (av D (av Dp w)) = 0 := by
    rw [cs_move hb cu (cv1_av hb cDp eDp cw gw) cD eD gu gDp, hDu, cs_zero]
  calc cs b u (av Go (av Kj β)) = cs b u (av P w) := by rw [h1]
    _ = cs b u (av One w) - cs b u (av D (av Dp w)) := by rw [e1, cs_sub hb gOne (vg_av hb eD gDp)]
    _ = cs b u β - cs b u (av It β) := by rw [e2, e3, sub_zero]; exact cs_sub hb gβ gIβ
    _ = cs b u β := by rw [cs_move hb cu cβ cI eI gu gβ, hIu, cs_zero, sub_zero]

end YMFlow.M3.Proofs.Compare
