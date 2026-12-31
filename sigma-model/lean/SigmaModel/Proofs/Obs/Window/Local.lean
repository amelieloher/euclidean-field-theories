module

public import SigmaModel.Statements.Obs.Window

/-!
# Locality of covariance windows
`WindowLocal`, paper L1156–L1159, L1174–L1175, L1199.
-/

public section

namespace SigmaModel

namespace ObsWindow

variable {V : Type} [DecidableEq V] {A d : V → V → ℝ} {E E' : Finset V} {K r v : ℝ}

omit [DecidableEq V] in
private theorem window_eq_of_agree (x : V)
    (h : ∀ z, d z x ≤ r → (z ∈ E ↔ z ∈ E')) :
    window d E r x = window d E' r x := by
  classical
  ext z
  simp only [window, Finset.mem_filter]
  by_cases hz : d z x ≤ r
  · simp [hz, h z hz]
  · simp [hz]

private theorem inv_eq_of_window_eq (y x : V)
    (h : window d E r x = window d E' r x) :
    windowInv A d E r v y x = windowInv A d E' r v y x := by
  classical
  let entry (S : Finset V) : ℝ :=
    if hm : y ∈ S ∧ x ∈ S then
      ((Matrix.of fun a b : S => A a b + if a = b then v else 0)⁻¹ ⟨y, hm.1⟩ ⟨x, hm.2⟩)
    else 0
  exact congrArg entry h

private theorem inv_zero_of_not_mem {y x : V} (h : y ∉ window d E r x) :
    windowInv A d E r v y x = 0 := by
  simp [windowInv, h]

private theorem cov_eq_of_windows_eq (y x : V)
    (hy : window d E r y = window d E' r y)
    (hx : window d E r x = window d E' r x) :
    windowCov A d E r v y x = windowCov A d E' r v y x := by
  unfold windowCov
  rw [inv_eq_of_window_eq y x hx, inv_eq_of_window_eq x y hy]

private theorem cov_zero_of_far (hd : IsSiteDist d K) {y x : V} (h : ¬ d y x ≤ r) :
    windowCov A d E r v y x = 0 := by
  classical
  have hx : ¬ d x y ≤ r := by simpa only [hd.symm x y] using h
  simp [windowCov, inv_zero_of_not_mem (by simp [window, h] : y ∉ window d E r x),
    inv_zero_of_not_mem (by simp [window, hx] : x ∉ window d E r y)]

private theorem shift_zero_of_far (hr : 0 ≤ r) (hd : IsSiteDist d K)
    (hA : ∀ y z, A y z ≠ 0 → d y z ≤ r) {y z : V} (h : ¬ d y z ≤ r) :
    A y z + (if y = z then v else 0) = 0 := by
  have hyz : y ≠ z := fun he => h (he ▸ (hd.self y).trans_le hr)
  simp [hyz, not_not.mp (mt (hA y z) h)]

private theorem defect_zero_of_far (hr : 0 ≤ r) (hd : IsSiteDist d K)
    (hA : ∀ y z, A y z ≠ 0 → d y z ≤ r) {y x : V} (h : ¬ d y x ≤ 2 * r) :
    windowDefect A d E r v y x = 0 := by
  have hyx : y ≠ x := fun he => h (he ▸ (hd.self y).trans_le (by linarith))
  unfold windowDefect
  split_ifs with hm
  · rw [Finset.sum_eq_zero, sub_zero]
    intro z _
    by_cases hz : d y z ≤ r
    · have hzx : ¬ d z x ≤ r := by
        intro hzx
        exact h ((hd.triangle y z x).trans (by linarith))
      rw [cov_zero_of_far hd hzx, mul_zero]
    · rw [shift_zero_of_far hr hd hA hz, zero_mul]
  · rfl

private theorem defect_eq_of_agree (hr : 0 ≤ r) (hd : IsSiteDist d K)
    (hA : ∀ y z, A y z ≠ 0 → d y z ≤ r) (y x : V)
    (h : ∀ z, d z y ≤ 2 * r ∨ d z x ≤ 2 * r → (z ∈ E ↔ z ∈ E')) :
    windowDefect A d E r v y x = windowDefect A d E' r v y x := by
  classical
  have hr₂ : r ≤ 2 * r := by linarith
  have hr₀ : 0 ≤ 2 * r := by positivity
  have hy := h y (Or.inl ((hd.self y).trans_le hr₀))
  have hx := h x (Or.inr ((hd.self x).trans_le hr₀))
  have hxm := window_eq_of_agree x fun z hz => h z (Or.inr (hz.trans hr₂))
  have heq : ∀ z, d z y ≤ r →
      windowCov A d E r v z x = windowCov A d E' r v z x := by
    intro z hz
    refine cov_eq_of_windows_eq z x (window_eq_of_agree z ?_) hxm
    intro w hw
    exact h w (Or.inl ((hd.triangle w z y).trans (by linarith)))
  have hsum (S : Finset V) :
      (∑ z ∈ S, (A y z + if y = z then v else 0) * windowCov A d S r v z x) =
        ∑ z ∈ window d S r y,
          (A y z + if y = z then v else 0) * windowCov A d S r v z x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hz'
    have hzy : ¬ d z y ≤ r := fun hzle => hz' (Finset.mem_filter.mpr ⟨hz, hzle⟩)
    rw [shift_zero_of_far hr hd hA (by simpa only [hd.symm y z] using hzy), zero_mul]
  have hwm := window_eq_of_agree y fun z hz => h z (Or.inl (hz.trans hr₂))
  have hs :
      (∑ z ∈ window d E r y, (A y z + if y = z then v else 0) * windowCov A d E r v z x) =
      ∑ z ∈ window d E' r y, (A y z + if y = z then v else 0) * windowCov A d E' r v z x := by
    refine Finset.sum_congr hwm fun z hz => ?_
    rw [heq z (Finset.mem_filter.mp hz).2]
  unfold windowDefect
  simp only [hsum E, hsum E', hs, hy, hx]

private theorem locality (hd : IsSiteDist d K) (hr : 0 ≤ r)
    (hA : ∀ y z, A y z ≠ 0 → d y z ≤ r) :
    (∀ y x, windowCov A d E r v y x ≠ 0 → d y x ≤ r) ∧
    (∀ y x, windowDefect A d E r v y x ≠ 0 → d y x ≤ 2 * r) ∧
    ∀ y x, (∀ z, d z y ≤ 2 * r ∨ d z x ≤ 2 * r → (z ∈ E ↔ z ∈ E')) →
      windowCov A d E r v y x = windowCov A d E' r v y x ∧
      windowDefect A d E r v y x = windowDefect A d E' r v y x ∧
      (x ∈ E → windowLog A d E r x = windowLog A d E' r x) := by
  refine ⟨fun y x => not_imp_comm.mp (cov_zero_of_far hd), ?_, ?_⟩
  · intro y x hn
    by_contra! hfar
    exact hn (defect_zero_of_far hr hd hA hfar.not_ge)
  · intro y x h
    have hr₂ : r ≤ 2 * r := by linarith
    have hy := window_eq_of_agree y fun z hz => h z (Or.inl (hz.trans hr₂))
    have hx := window_eq_of_agree x fun z hz => h z (Or.inr (hz.trans hr₂))
    refine ⟨cov_eq_of_windows_eq y x hy hx, defect_eq_of_agree hr hd hA y x h, fun _ => ?_⟩
    unfold windowLog
    congr 1
    funext t
    rw [inv_eq_of_window_eq (v := t) x x hx]

end ObsWindow

theorem WindowLocal.proof : WindowLocal.Stmt := by
  intro V _ A d cs Cs a₀ K r v hd hr _ _ hA E E'
  exact ObsWindow.locality hd hr hA.range

end SigmaModel
