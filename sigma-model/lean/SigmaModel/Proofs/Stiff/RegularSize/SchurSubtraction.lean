module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Proofs.Compact.Force.Prediction
public import SigmaModel.Proofs.Compact.Quartic.Quadratic

/-! # Size bounds for the outgoing quadratic in RegularSizeEstimate (P2:L2664–2666). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact SigmaModel.Pred
open scoped Matrix

private theorem Q_row_sum_le (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) :
    ∑ x, g.Q φ Y x ≤ 1 := by
  unfold Grid.Q
  rw [← Finset.sum_div]
  by_cases h : (∑ x, g.raw φ Y x) = 0
  · simp [h]
  · rw [div_self h]

/-- The Schur kernel inherits the block decay of the prediction, including its diagonal. -/
theorem schur_entry_bound {g : Grid} {φ K a B} (hφ : IsBump φ) (hB : 0 ≤ B)
    (hP : g.PredictionBound φ K a B) (Y Z : g.Y) :
    |GridSchur g φ K Y Z| ≤ (1+B) * Real.exp (-a * siteDist Y Z) := by
  classical
  have hI : |(1 : Matrix g.Y g.Y ℝ) Y Z| ≤ Real.exp (-a * siteDist Y Z) := by
    by_cases h : Y = Z
    · subst Z
      simp [siteDist]
    · simp [Matrix.one_apply_ne h, Real.exp_nonneg]
  have hQP : |(g.Q φ * g.P φ K) Y Z| ≤ B * Real.exp (-a * siteDist Y Z) := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ x, g.Q φ Y x * (B * Real.exp (-a * siteDist Y Z)) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : g.index x = Y
        · rw [abs_mul, abs_of_nonneg (CompactForce.Q_nonneg hφ g _ _)]
          apply mul_le_mul_of_nonneg_left _ (CompactForce.Q_nonneg hφ g _ _)
          have h := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg g.L)
            (abs_nonneg (g.P φ K (x + step g.fine g.fine 0) Z - g.P φ K x Z)))).trans
              (hP x Z 0)
          simpa only [hx] using h
        · rw [CompactForce.Q_support g φ _ _ hx, zero_mul, zero_mul, abs_zero]
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (Q_row_sum_le g φ Y) (by positivity :
            0 ≤ B * Real.exp (-a * siteDist Y Z))
  change |(1 : Matrix g.Y g.Y ℝ) Y Z - (g.Q φ * g.P φ K) Y Z| ≤ _
  exact (abs_sub _ _).trans ((add_le_add hI hQP).trans_eq (by ring))

private theorem pair_jet_bound (n m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q q' : Sph n) (u : Fin m → Amb n × Amb n),
      (∀ i, ‖u i‖ ≤ 1) →
      |iteratedFDeriv ℝ m CompactQuartic.pairFunction ((q : Amb n), (q' : Amb n)) u| ≤ A := by
  let K := Metric.sphere (0 : Amb n) 1 ×ˢ Metric.sphere (0 : Amb n) 1
  have hK : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hc : ContinuousOn (iteratedFDeriv ℝ m (CompactQuartic.pairFunction (n := n))) K := by
    intro p hp
    have h₁ : p.1 ≠ 0 := CompactQuartic.spin_ne_zero ⟨p.1, hp.1⟩
    have h₂ : p.2 ≠ 0 := CompactQuartic.spin_ne_zero ⟨p.2, hp.2⟩
    exact ((CompactQuartic.pair_smooth h₁ h₂).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨1 + max 0 A, by positivity, ?_⟩
  intro q q' u hu
  have hp : ((q : Amb n), (q' : Amb n)) ∈ K := ⟨q.2, q'.2⟩
  change ‖iteratedFDeriv ℝ m CompactQuartic.pairFunction ((q : Amb n), (q' : Amb n)) u‖ ≤ _
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hu i))).trans ?_
  linarith [hA _ hp, le_max_right (0 : ℝ) A]

/-- Localized jets of an arbitrary exponentially decaying spin quadratic.
The full kernel rate is available because distinct labelled sites leave at most
two ordered pairs in the derivative. -/
theorem spinQuadratic_jet_size (n m : ℕ) (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (K : Matrix (Site R R) (Site R R) ℝ)
      (B : ℝ), 0 ≤ B → (∀ x y, |K x y| ≤ B * Real.exp (-a * siteDist x y)) →
      ∀ (q : Config (Site R R) n) (I : Fin m → Site R R) (v : Fin m → Amb n),
        (∀ i, ‖v i‖ ≤ 1) →
        |jet (spinQuadratic K) q I v| ≤ C * B * Real.exp (-a * diameter I) := by
  obtain ⟨A, hA, hpair⟩ := pair_jet_bound n m
  obtain ⟨P, hP, hmass⟩ := CompactQuartic.exp_mass ha
  let C := A * (1 + P)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R _ K B hB hK q I v hv
  classical
  let i₀ : Fin m := ⟨0, hm⟩
  let o := I i₀
  let f (x y : Site R R) := (K x y / 2) *
    iteratedFDeriv ℝ m CompactQuartic.pairFunction ((q x : Amb n), (q y : Amb n))
      (fun i => CompactQuartic.pairProjection x y (Pi.single (I i) (v i)))
  rw [CompactQuartic.quadratic_jet_sum]
  change |∑ x, ∑ y, f x y| ≤ _
  have hzero (x y : Site R R) (h : ∃ i, x ≠ I i ∧ y ≠ I i) : f x y = 0 := by
    obtain ⟨i, hx, hy⟩ := h
    simp only [f, CompactQuartic.pairJet_zero q I v x y i hx hy, mul_zero]
  have hterm (x y : Site R R) : |f x y| ≤ (A * B / 2) * Real.exp (-a * siteDist x y) := by
    unfold f
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (B * Real.exp (-a * siteDist x y) / 2) * A := by
        gcongr
        · exact hK x y
        · exact hpair (q x) (q y) _
            (fun i => CompactQuartic.pairProjection_single_norm _ _ _ _ (hv i))
      _ = _ := by ring
  by_cases hsame : ∀ i, I i = o
  · have hdiam : diameter I = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply CompactQuartic.diameter_le I
      intro j k
      simp [hsame j, hsame k, siteDist]
    have hf := CompactQuartic.pair_sum_bound f o (by positivity : 0 ≤ A * B / 2)
      (hmass R o) hterm (fun x y hx hy => hzero x y ⟨i₀, hx, hy⟩)
    rw [hdiam]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    refine hf.trans ?_
    dsimp [C]
    have hn : 0 ≤ A * B := by positivity
    linear_combination hn
  · push Not at hsame
    obtain ⟨j, hj⟩ := hsame
    let p := I j
    have hp : p ≠ o := hj
    have hpairs (x y : Site R R) (hx : f x y ≠ 0) :
        x = o ∧ y = p ∨ x = p ∧ y = o := by
      have h₀ : x = o ∨ y = o := by
        by_contra! hc
        exact hx (hzero x y ⟨i₀, hc.1, hc.2⟩)
      have h₁ : x = p ∨ y = p := by
        by_contra! hc
        exact hx (hzero x y ⟨j, hc.1, hc.2⟩)
      rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
      · exact (hp (h₁.symm.trans h₀)).elim
      · exact Or.inl ⟨h₀, h₁⟩
      · exact Or.inr ⟨h₁, h₀⟩
      · exact (hp (h₁.symm.trans h₀)).elim
    have hsum : (∑ x, ∑ y, f x y) = f o p + f p o := by
      have he (x y : Site R R) : f x y =
          (if x = o ∧ y = p then f o p else 0) +
            (if x = p ∧ y = o then f p o else 0) := by
        by_cases h₁ : x = o ∧ y = p
        · obtain ⟨rfl, rfl⟩ := h₁
          simp [hp, Ne.symm hp]
        by_cases h₂ : x = p ∧ y = o
        · obtain ⟨rfl, rfl⟩ := h₂
          simp [hp, Ne.symm hp]
        have hz : f x y = 0 := by
          by_contra hf
          exact (hpairs x y hf).elim h₁ h₂
        simp only [hz, ite_eq_right h₁, ite_eq_right h₂, add_zero]
      calc
        _ = ∑ x, ∑ y, ((if x = o ∧ y = p then f o p else 0) +
            (if x = p ∧ y = o then f p o else 0)) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl fun y _ => he x y)
        _ = _ := by
          simp [Finset.sum_add_distrib, Finset.sum_ite_irrel, ite_and]
    have hlocal (x y : Site R R) :
        |f x y| ≤ (A * B / 2) * Real.exp (-a * diameter I) := by
      by_cases h : ∀ i, I i = x ∨ I i = y
      · refine (hterm x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (by positivity))
        have h' : (diameter I : ℝ) ≤ siteDist x y := by
          exact_mod_cast CompactQuartic.diameter_pair I x y h
        exact mul_le_mul_of_nonpos_left h' (neg_nonpos.mpr ha.le)
      · push Not at h
        obtain ⟨i, hx, hy⟩ := h
        rw [hzero _ _ ⟨i, Ne.symm hx, Ne.symm hy⟩, abs_zero]
        positivity
    rw [hsum]
    refine (abs_add_le _ _).trans ((add_le_add (hlocal o p) (hlocal p o)).trans ?_)
    dsimp [C]
    have hn : 0 ≤ A * P * B * Real.exp (-a * diameter I) := by positivity
    linear_combination hn


private theorem normalized_scale {X : Type*} {n : ℕ} (U : Config X n → ℝ) (θ : ℝ) :
    normalizedExtension (fun q => θ * U q) = fun w => θ • normalizedExtension U w := by
  funext w
  unfold normalizedExtension
  by_cases h : ∀ x, w x ≠ 0
  · rw [dite_eq_left h, dite_eq_left h]
    rfl
  · rw [dite_eq_right h, dite_eq_right h, smul_zero]

private theorem jet_scale {R n m : ℕ} [NeZero R] {τ : ℝ}
    {U : Config (Site R R) n → ℝ}
    (hU : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension U) (ambientChart (chart τ)))
    (θ : ℝ) {q : Config (Site R R) n} (hq : q ∈ chart τ)
    (I : Fin m → Site R R) (v : Fin m → Amb n) :
    jet (fun q => θ * U q) q I v = θ * jet U q I v := by
  unfold jet
  rw [normalized_scale, iteratedFDeriv_const_smul_apply']
  · rfl
  · exact (CompactQuartic.smooth_at_config hU hq).of_le (by simp)

private theorem spinQuadratic_add {R n : ℕ} [NeZero R]
    (K S : Matrix (Site R R) (Site R R) ℝ) (q : Config (Site R R) n) :
    spinQuadratic (K + S) q = spinQuadratic K q + spinQuadratic S q := by
  simp only [spinQuadratic, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private theorem spinQuadratic_smul {R n : ℕ} [NeZero R] (θ : ℝ)
    (K : Matrix (Site R R) (Site R R) ℝ) (q : Config (Site R R) n) :
    spinQuadratic (θ • K) q = θ * spinQuadratic K q := by
  simp only [spinQuadratic, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Separate the given Schur error from the free-energy estimate at the input
strength, then divide by the trial ratio. -/
theorem outgoing_remainder_size (n m : ℕ) (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (K S : Matrix (Site R R) (Site R R) ℝ)
      (U : Config (Site R R) n → ℝ) (τ θ E B : ℝ), 1/2 ≤ θ → 0 ≤ B → 0 ≤ E →
      ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension U) (ambientChart (chart τ)) →
      (∀ x y, |(θ • K - S) x y| ≤ B * Real.exp (-a * siteDist x y)) →
      ∀ q ∈ chart τ, ∀ (I : Fin m → Site R R) (v : Fin m → Amb n), (∀ i, ‖v i‖ ≤ 1) →
      |jet (remainder S (fun q => θ * U q)) q I v| ≤ E * Real.exp (-a * diameter I) →
      |jet (remainder K U) q I v| ≤ 2 * (E+C*B) * Real.exp (-a * diameter I) := by
  obtain ⟨C, hC, hqjet⟩ := spinQuadratic_jet_size n m hm ha
  refine ⟨C, hC, ?_⟩
  intro R _ K S U τ θ E B hθ hB hE hU hKS q hq I v hv hj
  let F := remainder K U
  let F₁ := remainder S (fun q => θ*U q)
  let G := spinQuadratic (θ • K - S) (n := n)
  have hF : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension F)
      (ambientChart (chart τ)) := by
    rw [CompactQuartic.remainder_extension]
    exact hU.sub (CompactQuartic.quadratic_smooth K)
  have hscaled : (fun q => θ * F q) = F₁ - G := by
    funext q
    have hK : θ • K = S + (θ • K - S) := by abel
    have he := spinQuadratic_add S (θ • K - S) q
    rw [← hK, spinQuadratic_smul] at he
    simp only [F, F₁, G, remainder, Pi.sub_apply]
    linarith
  have hF₁ : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension F₁)
      (ambientChart (chart τ)) := by
    rw [CompactQuartic.remainder_extension]
    apply ContDiffOn.sub _ (CompactQuartic.quadratic_smooth S)
    rw [normalized_scale]
    exact hU.const_smul θ
  have hjet : θ * jet F q I v = jet F₁ q I v - jet G q I v := by
    rw [← jet_scale hF θ hq, hscaled]
    unfold jet
    have he : normalizedExtension (F₁ - G) =
        normalizedExtension F₁ - normalizedExtension G := by
      funext w
      unfold normalizedExtension
      by_cases h : ∀ x, w x ≠ 0
      · simp only [Pi.sub_apply, dite_eq_left h]
      · simp only [Pi.sub_apply, dite_eq_right h, sub_zero]
    rw [he, iteratedFDeriv_sub_apply
      ((CompactQuartic.smooth_at_config hF₁ hq).of_le (by simp))
      ((CompactQuartic.smooth_at_config (CompactQuartic.quadratic_smooth _) hq).of_le
        (by simp))]
    rfl
  have hg := hqjet R (θ • K - S) B hB hKS q I v hv
  have hθn : 0 ≤ θ := by linarith
  have h := abs_sub (jet F₁ q I v) (jet G q I v)
  rw [← hjet, abs_mul, abs_of_nonneg hθn] at h
  have hb : (1/2 : ℝ) * |jet F q I v| ≤ (E+C*B) * Real.exp (-a * diameter I) := by
    refine (mul_le_mul_of_nonneg_right hθ (abs_nonneg _)).trans
      (h.trans ((add_le_add hj hg).trans_eq (by ring)))
  change |jet F q I v| ≤ _
  linarith


end SigmaModel.RegularSizeEstimate
