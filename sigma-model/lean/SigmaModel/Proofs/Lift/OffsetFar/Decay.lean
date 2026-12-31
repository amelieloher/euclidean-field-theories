module

public import SigmaModel.Proofs.Lift.OffsetFar.Scales

/-! LiftOffsetFar. Exponential decay of the offset tensor from the two marginal derivative bounds,
L4106–L4109. -/

public section

namespace SigmaModel.LiftOffsetFar

open Classical MeasureTheory Bg Tools
open scoped ENNReal

noncomputable section

private theorem sep_length {G : Type} [Fintype G] [AddCommGroup G] (T : Periods G)
    {n : ℕ} (w : LocWord G n) {δ L : ℝ} (hδ : 0 < δ)
    (hsep : ∃ l ∈ w, ∃ k ∈ w, δ ≤ L * T.graphDist l.1 k.1) : 2 ≤ w.length := by
  cases w with
  | nil => simp at hsep
  | cons a w =>
    cases w with
    | nil =>
      obtain ⟨l, hl, k, hk, hd⟩ := hsep
      rw [List.mem_singleton.mp hl, List.mem_singleton.mp hk, ObsLoads.graphDist_self] at hd
      simp at hd
      linarith
    | cons a w => simp

theorem pointwise_decay {n J h k L Dcut E : ℕ} (hn : 3 ≤ n) (hh : 0 < h) (hL : 2 ≤ L)
    (X : TorusChain) (i : Fin J) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (A : ℕ → ℝ) (U : LiftKernel (X.Grp i) (X.Grp (i.val + 1)) n)
    (N P Cfar cfar : ℝ) (hN : 0 < N) (hP : 0 < P) (hCfar : 0 < Cfar) (hcfar : 0 < cfar)
    (data : ComponentData X i (g i) U (Real.log (b i)) (P * b i ^ E) (h + 1) k)
    (hsteps : ∀ j < J, (g j).IsRegular A ∧ 0 < b j) (hside : (g i).side = L)
    (hb : 1 ≤ b i) (hbnext : 0 < b (i.val + 1)) (hcomp : b (i.val + 1) ≤ 2 * b i)
    (hk : (k : ℝ) ≤ N * b i ^ 36)
    (hlog : 16 * ((h + 1 : ℕ) : ℝ) * Real.log (b i) ^ 18 ≤ b i)
    (hlarge : 2 * (L : ℝ) * 2 ^ (Dcut + 1) ≤ b i) (hlarge' : 4 * (L : ℝ) < b i)
    (p : ℝ) (hp : 1 ≤ p)
    (hword : ∀ (j : Fin (J + 1)), (j = i.castSucc ∨ j = i.succ) →
      ∀ (w : LocWord (X.Grp j) n) (l : ℕ), 2 ≤ w.length → w.length ≤ h + 1 → w.IsUnit →
        (∃ a ∈ w, ∃ a' ∈ w, l ≤ (X.per j).graphDist a.1 a'.1) →
        b j.val ^ (Dcut + 1) ≤ (l : ℝ) →
        eLpNorm (fun q : X.LocHistory J n => locWordDeriv w
          (X.locAction g b β j.val) (q j)) (ENNReal.ofReal p) (X.locHistoryLaw g b β J) ≤
          ENNReal.ofReal (Cfar * Real.exp (-cfar * l / b j.val ^ Dcut))) :
    ∀ (τ : RotPlane n) (z : Fin h → X.Grp (i.val + 1)),
      b i ^ (Dcut + 3) < X.liftOffsetRadius i z →
      ∀ Y : X.Grp (i.val + 1),
        eLpNorm (fun q : X.LocHistory J n =>
          X.liftOffsetTensor g b β i U τ Y (fun j => Y + z j) (q i.castSucc) (q i.succ))
          (ENNReal.ofReal p) (X.locHistoryLaw g b β J) ≤
        ENNReal.ofReal (((N * (h + 2) * P) ^ (h + 1) * (2 * Cfar)) *
          b i ^ ((36 + E) * (h + 1)) *
          Real.exp (-(cfar / (2 * L * 2 ^ Dcut)) * X.liftOffsetRadius i z / b i ^ Dcut)) := by
  obtain ⟨F, hF, he, hfar⟩ := reverse_far_extension X hn g b β A J i hsteps data.coarse
  intro τ z hz Y
  let R := X.liftOffsetRadius i z
  let δ := R / 2
  let c := cfar / (2 * L * 2 ^ Dcut)
  have hR : b i < R := (by
    simpa only [pow_one] using pow_le_pow_right₀ hb (show 1 ≤ Dcut + 3 by omega) :
      b i ≤ b i ^ (Dcut + 3)).trans_lt hz
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ' : 2 * ((g i).side : ℝ) < δ := by rw [hside]; dsimp [δ]; linarith
  have hgap : 4 * ((h + 1 : ℕ) : ℝ) * (2 * Real.log (b i) ^ 18) + δ ≤ R := by
    dsimp [δ]; linarith
  let B := ENNReal.ofReal (Cfar * Real.exp (-c * R / b i ^ Dcut))
  have hB (j : Fin (J + 1)) (hj : j = i.castSucc ∨ j = i.succ)
      (w : LocWord (X.Grp j) n) (hw : w.length ≤ h + 1) (hu : w.IsUnit)
      (hsep : ∃ l ∈ w, ∃ k ∈ w, δ ≤ (g i).side * (X.per j).graphDist l.1 k.1) :
      eLpNorm (fun q : X.LocHistory J n => locWordDeriv w
        (X.locAction g b β j.val) (q j)) (ENNReal.ofReal p) (X.locHistoryLaw g b β J) ≤ B := by
    have hlen := sep_length (X.per j) w hδ hsep
    obtain ⟨a, ha, a', ha', hd⟩ := hsep
    let l := (X.per j).graphDist a.1 a'.1
    have hb' : 0 < b j := by
      rcases hj with rfl | rfl
      · exact zero_lt_one.trans_le hb
      · exact hbnext
    have hbc' : b j ≤ 2 * b i := by
      rcases hj with rfl | rfl
      · change b i ≤ 2 * b i; linarith
      · exact hcomp
    rw [hside] at hd
    obtain ⟨hll, hrate⟩ := separated_scale Dcut hb hb' hbc'
      (by exact_mod_cast (show 0 < L by omega)) hcfar hlarge hz l hd
    refine (hword j hj w l hlen hw hu ⟨a, ha, a', ha', le_rfl⟩ hll).trans ?_
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) hCfar.le
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hact := hfar Y (h + 1) δ hδ' (ENNReal.ofReal p) B hp'
    (hB i.castSucc (Or.inl rfl)) (hB i.succ (Or.inr rfl))
  refine (component_bound hh X i g b β U _ _ data F hF he τ Y z
    (ENNReal.ofReal p) (B + B) hp' δ hδ hgap hact).trans ?_
  exact growth_cost h E hb hN hP hCfar k hk c R Dcut

end
end SigmaModel.LiftOffsetFar
