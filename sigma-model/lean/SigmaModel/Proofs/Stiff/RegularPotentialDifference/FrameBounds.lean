module

public import SigmaModel.Proofs.Stiff.RegularPotentialDifference.Frame
public import SigmaModel.Proofs.Stiff.RegularPotentialDifference.Spatial
public import SigmaModel.Proofs.Compact.Minimum.LinearCompose

/-! # Frame difference in mixed directions for RegularPotentialDifference (P2:L2681–2687). -/

public section

open SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.RegularPotentialDifference

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}

@[expose] def shiftedFrame (T : Endpoint D) (x : g.X) (p : Joint g d) :=
  ambientFrame T x (base T + p.1)

theorem shiftedFrame_smooth (T : Endpoint D) (x : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (shiftedFrame T x) 0 := by
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : Joint g d => base T + p.1) 0 :=
    contDiffAt_const.add contDiffAt_fst
  have he : base T + (0 : Joint g d).1 = base T := add_zero _
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (ambientFrame T x) (base T + (0 : Joint g d).1) :=
    he.symm ▸ ambientFrame_smooth T x
  exact ContDiffAt.comp (f := fun p : Joint g d => base T + p.1)
    (g := ambientFrame T x) 0 hs h

private theorem opNorm_le_unit {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u, ‖u‖ ≤ 1 → ‖L u‖ ≤ B) : ‖L‖ ≤ B := by
  apply L.opNorm_le_bound' hB
  intro u hn
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ hn]
  have he : u = ‖u‖ • v := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  conv_lhs => rw [he, map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg u)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h v hv.le) (norm_nonneg _)

private theorem shiftFrame_derivative (T : Endpoint D) (x : g.X) {j : ℕ}
    (v : Fin j → Joint g d) :
    iteratedFDeriv ℝ j (shiftedFrame T x) 0 v =
      iteratedFDeriv ℝ j (ambientFrame T x) (base T) (fun i => (v i).1) := by
  let L := ContinuousLinearMap.fst ℝ (Coarse g d) (EuclidCoords g.X d)
  let f := fun w => ambientFrame T x (base T + w)
  change iteratedFDeriv ℝ j (f ∘ L) 0 v = _
  have hs : ContDiffAt ℝ j f 0 := by
    have h := (ambientFrame_smooth T x).of_le (show (j : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by simp)
    have hh : ContDiffAt ℝ j (ambientFrame T x) (base T + 0) := (add_zero (base T)).symm ▸ h
    exact hh.comp 0 (contDiffAt_const.add contDiffAt_id)
  have hsf : ContDiffAt ℝ j f (L 0) := by simpa only [map_zero] using hs
  rw [CompactMinimumTools.iteratedFDeriv_comp_linear_at L f 0 j hsf v, map_zero]
  change iteratedFDeriv ℝ j (fun w => ambientFrame T x (base T + w)) 0 _ = _
  rw [iteratedFDeriv_comp_add_left, add_zero]
  rfl

private theorem ambientFrame_jet_apply (T : Endpoint D) (x : g.X) (u : Amb d)
    {j : ℕ} (I : Fin j → g.Y) (v : Fin j → Amb (d+1)) :
    iteratedFDeriv ℝ j (ambientFrame T x) (base T) (fun i => Pi.single (I i) (v i)) u =
      jet (fun W => D.localFrame T.V T.E W x u) T.V I v := by
  let L := ContinuousLinearMap.apply ℝ (Amb (d+1)) u
  have hh : ContDiffAt ℝ j (ambientFrame T x) (base T) :=
    (ambientFrame_smooth T x).of_le (by simp)
  have he : L ∘ ambientFrame T x =
      normalizedExtension (fun W => D.localFrame T.V T.E W x u) := ambientFrame_apply T x u
  unfold jet
  change _ = iteratedFDeriv ℝ j (normalizedExtension (fun W => D.localFrame T.V T.E W x u))
    (base T) _
  rw [← he, L.iteratedFDeriv_comp_left hh le_rfl]
  rfl

/-- Transfer the frame comparison to ambient mixed jets, including the order-zero frame. -/
theorem shiftedFrame_bounds (T₀ T₁ : Endpoint D) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hτ : D.tests.τ ≤ 1) (x : g.X)
    (hzero : 0 < changedDist T₀.V T₁.V (g.index x) → ∀ u : Amb d,
      ‖T₁.E x u - T₀.E x u‖ ≤
        C * D.tests.τ * Real.exp (-r * changedDist T₀.V T₁.V (g.index x)) * ‖u‖)
    (hpos : ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ∀ (J : Fin j → g.Y) (w : Fin j → Amb (d+1)),
        (∀ i, ‖w i‖ ≤ 1) → ∀ u : Amb d, ‖u‖ ≤ 1 →
        let s := ∑ i, (siteDist (g.index x) (J i) : ℝ)
        ‖jet (fun W => D.localFrame T₁.V T₁.E W x u) T₁.V J w‖ ≤ C * Real.exp (-r*s) ∧
        ‖jet (fun W => D.localFrame T₁.V T₁.E W x u) T₁.V J w -
          jet (fun W => D.localFrame T₀.V T₀.E W x u) T₀.V J w‖ ≤
          C * Real.exp (-r * (changedDist T₀.V T₁.V (g.index x) + s)))
    {m j : ℕ} (hj : j ≤ 7)
    (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)) (hv : ∀ i, ‖(v i).2‖ ≤ 1)
    (σ : Fin j → Fin m) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hwx : ∀ i y, I i = .inr y → Real.exp (-r * siteDist (g.index x) y) ≤ w i) :
    let u := fun i => direction (I (σ i)) (v (σ i))
    let K := 2*(1+C) * ∏ i, w (σ i)
    (‖iteratedFDeriv ℝ j (shiftedFrame T₀ x) 0 u‖ ≤ K ∧
      ‖iteratedFDeriv ℝ j (shiftedFrame T₁ x) 0 u‖ ≤ K) ∧
    ‖iteratedFDeriv ℝ j (shiftedFrame T₁ x - shiftedFrame T₀ x) 0 u‖ ≤
      K * Real.exp (-r * changedDist T₀.V T₁.V (g.index x)) := by
  intro u K
  have hD0 := changedDist_nonneg T₀.V T₁.V (g.index x)
  let R := Real.exp (-r * changedDist T₀.V T₁.V (g.index x))
  have hR : R ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hD0)
  have hR0 : 0 ≤ R := Real.exp_nonneg _
  have hK : 0 ≤ K := mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hw (σ i))
  rw [iteratedFDeriv_sub_apply ((shiftedFrame_smooth T₁ x).of_le (by simp))
    ((shiftedFrame_smooth T₀ x).of_le (by simp)), sub_apply,
    shiftFrame_derivative, shiftFrame_derivative]
  by_cases hz : j = 0
  · subst j
    simp only [iteratedFDeriv_zero_apply, K, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have he (T : Endpoint D) (a : Amb d) : ambientFrame T x (base T) a = T.E x a := by
      change (fun w => ambientFrame T x w a) (base T) = _
      rw [ambientFrame_apply]
      change normalizedExtension (fun W => D.localFrame T.V T.E W x a)
        (fun y => (T.V y : Amb (d+1))) = _
      rw [CompactMinimumTools.normalizedExtension_coe, ← frameMap_apply, frameMap_base]
    have hnorm (T : Endpoint D) (a : Amb d) : ‖T.E x a‖ = ‖a‖ := by
      rw [(T.frame x).2.1.choose_spec]
      exact (T.frame x).2.1.choose.norm_map a
    have hsize (T : Endpoint D) : ‖ambientFrame T x (base T)‖ ≤ 2*(1+C) := by
      refine opNorm_le_unit _ (by positivity) fun a ha => ?_
      rw [he, hnorm]
      linarith
    refine ⟨⟨hsize _, hsize _⟩, opNorm_le_unit _ (by positivity) fun a ha => ?_⟩
    rw [sub_apply, he, he]
    by_cases hDpos : 0 < changedDist T₀.V T₁.V (g.index x)
    · have h := hzero hDpos a
      change ‖T₁.E x a - T₀.E x a‖ ≤ 2*(1+C)*R
      refine h.trans ?_
      calc
        C * D.tests.τ * R * ‖a‖ ≤ C * R * ‖a‖ := by
          gcongr
          exact mul_le_of_le_one_right hC hτ
        _ ≤ C * R := mul_le_of_le_one_right (mul_nonneg hC hR0) ha
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hR0
    · have hDe : changedDist T₀.V T₁.V (g.index x) = 0 :=
        le_antisymm (le_of_not_gt hDpos) hD0
      rw [hDe, mul_zero, Real.exp_zero, mul_one]
      exact (norm_sub_le _ _).trans (by rw [hnorm, hnorm]; linarith)
  · by_cases hcoarse : ∀ i : Fin j, ∃ y, I (σ i) = .inr y
    · choose J hJ using hcoarse
      let vs := fun i => (v (σ i)).2
      have he : (fun i => (u i).1) = fun i => Pi.single (J i) (vs i) := by
        funext i
        simp only [u, hJ, direction, vs]
      rw [he]
      have hprod : Real.exp (-r * ∑ i, (siteDist (g.index x) (J i) : ℝ)) ≤ ∏ i, w (σ i) := by
        rw [Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) fun i _ => hwx (σ i) (J i) (hJ i)
      have h₁ (a : Amb d) (ha : ‖a‖ ≤ 1) := hpos j (Nat.one_le_iff_ne_zero.mpr hz)
        (hj.trans (by decide)) J vs (fun i => hv (σ i)) a ha
      have hA (a : Amb d) (ha : ‖a‖ ≤ 1) :
          ‖iteratedFDeriv ℝ j (ambientFrame T₁ x) (base T₁)
            (fun i => Pi.single (J i) (vs i)) a‖ ≤ C * ∏ i, w (σ i) := by
        rw [ambientFrame_jet_apply]
        exact ((h₁ a ha).1).trans (mul_le_mul_of_nonneg_left hprod hC)
      have hB (a : Amb d) (ha : ‖a‖ ≤ 1) :
          ‖(iteratedFDeriv ℝ j (ambientFrame T₁ x) (base T₁)
            (fun i => Pi.single (J i) (vs i)) -
            iteratedFDeriv ℝ j (ambientFrame T₀ x) (base T₀)
              (fun i => Pi.single (J i) (vs i))) a‖ ≤ C * (∏ i, w (σ i)) * R := by
        rw [sub_apply, ambientFrame_jet_apply, ambientFrame_jet_apply]
        refine ((h₁ a ha).2).trans ?_
        rw [mul_add, Real.exp_add]
        calc
          _ = C * Real.exp (-r * ∑ i, (siteDist (g.index x) (J i) : ℝ)) * R := by
            dsimp [R]
            ring
          _ ≤ _ := by gcongr
      have hp0 : 0 ≤ ∏ i, w (σ i) := Finset.prod_nonneg fun i _ => hw (σ i)
      have hCK : C * (∏ i, w (σ i)) ≤ K := mul_le_mul_of_nonneg_right (by linarith) hp0
      refine ⟨⟨?_, opNorm_le_unit _ hK (fun a ha => (hA a ha).trans hCK)⟩, ?_⟩
      · refine opNorm_le_unit _ hK fun a ha => ?_
        have ht := norm_le_norm_sub_add
          (iteratedFDeriv ℝ j (ambientFrame T₀ x) (base T₀)
            (fun i => Pi.single (J i) (vs i)) a)
          (iteratedFDeriv ℝ j (ambientFrame T₁ x) (base T₁)
            (fun i => Pi.single (J i) (vs i)) a)
        rw [norm_sub_rev] at ht
        have hb := hB a ha
        rw [sub_apply] at hb
        refine ht.trans ((add_le_add hb (hA a ha)).trans ?_)
        have hbp := mul_le_of_le_one_right (mul_nonneg hC hp0) hR
        dsimp only [K]
        nlinarith
      · exact opNorm_le_unit _ (mul_nonneg hK hR0)
          fun a ha => (hB a ha).trans (mul_le_mul_of_nonneg_right hCK hR0)
    · push Not at hcoarse
      obtain ⟨i, hi⟩ := hcoarse
      have hi0 : (u i).1 = 0 := by
        cases he : I (σ i) with
        | inl y => simp [u, direction, he]
        | inr y => exact (hi y he).elim
      rw [(iteratedFDeriv ℝ j (ambientFrame T₀ x) (base T₀)).map_coord_zero i hi0,
        (iteratedFDeriv ℝ j (ambientFrame T₁ x) (base T₁)).map_coord_zero i hi0,
        sub_zero, norm_zero]
      exact ⟨⟨hK, hK⟩, mul_nonneg hK hR0⟩

end
end SigmaModel.RegularPotentialDifference
