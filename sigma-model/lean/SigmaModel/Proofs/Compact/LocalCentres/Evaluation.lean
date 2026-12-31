module

public import SigmaModel.Proofs.Compact.LocalCentres.PatchRead
public import SigmaModel.Proofs.Compact.LocalCentres.Average
public import SigmaModel.Proofs.Compact.LocalCentres.FoldedSegment

/-!
# Analytic estimates for a local orientation average (P2:L1080–1084)

The construction uses only finitely many patch evaluations at each fine site.
The estimates below apply to either the cut-grid or reference-grid recipes.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactLocalCentres

variable {g : Grid} {x : g.X} {n j : ℕ} {τ B η D ηloc Bnear : ℝ}
variable {J : Type*} [Fintype J] [Nonempty J]

@[expose] def evaluationTerm (F : J → PatchMapData j n τ B η D ηloc Bnear)
    (r : J → PatchRead g x j) (a : J) (V : Config g.Y n) : Sph n :=
  (F a).F (V ∘ (r a).f)

@[expose] noncomputable def evaluation (F : J → PatchMapData j n τ B η D ηloc Bnear)
    (r : J → PatchRead g x j) (V : Config g.Y n) : Sph n :=
  normalizedAvg (evaluationTerm F r) (fun V => V (g.index x)) V

omit [Fintype J] [Nonempty J] in
theorem evaluationTerm_near (F : J → PatchMapData j n τ B η D ηloc Bnear)
    (r : J → PatchRead g x j) (a : J) (V : Config g.Y n) (hV : V ∈ chart (8 * τ)) :
    ‖(evaluationTerm F r a V : Amb n) - V (g.index x)‖ ≤ Bnear * τ := by
  have h := (F a).near _ ((r a).chart V hV)
  change ‖(evaluationTerm F r a V : Amb n) - V ((r a).f 0)‖ ≤ _ at h
  simpa only [(r a).zero] using h

theorem evaluation_close (F : J → PatchMapData j n τ B η D ηloc Bnear)
    (r : J → PatchRead g x j) (V : Config g.Y n) (e : Sph n)
    (ε : ℝ) (hε : ε < 1) (h : ∀ a, ‖(evaluationTerm F r a V : Amb n) - e‖ ≤ ε) :
    ‖(evaluation F r V : Amb n) - e‖ ≤ 2 * ε :=
  normalizedAvg_dist (evaluationTerm F r) _ V e ε hε h

theorem evaluation_average_half (F : J → PatchMapData j n τ B η D ηloc Bnear)
    (r : J → PatchRead g x j) (hnear : Bnear * τ ≤ 1 / 2)
    (V : Config g.Y n) (hV : V ∈ chart (8 * τ)) :
    (1 / 2 : ℝ) ≤ ‖averageSpin (evaluationTerm F r) V‖ := by
  have h := averageSpin_dist (evaluationTerm F r) V (V (g.index x)) (Bnear * τ)
    (fun a => evaluationTerm_near F r a V hV)
  have h' := norm_sub_norm_le (V (g.index x) : Amb n) (averageSpin (evaluationTerm F r) V)
  have hn := (V (g.index x)).property
  rw [Metric.mem_sphere, dist_zero_right] at hn
  rw [hn, norm_sub_rev] at h'
  linarith

theorem evaluation_smooth (F : J → PatchMapData j n τ B η D ηloc Bnear)
    (r : J → PatchRead g x j) (hnear : Bnear * τ ≤ 1 / 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun V => (evaluation F r V : Amb n)))
      (ambientChart (chart (8 * τ))) := by
  apply normalizedAvg_smooth _ _ _ (isOpen_chart _)
  · intro a
    exact smooth_pullback (r a).f (fun q => ((F a).F q : Amb n))
      (patchChart _) (chart _) (isOpen_patchChart _) (isOpen_chart _)
      (F a).smooth (fun V hV => (r a).chart V hV)
  · intro V hV
    exact norm_ne_zero_iff.mp (by linarith [evaluation_average_half F r hnear V hV])

omit [Nonempty J] in
theorem evaluation_local (F : J → PatchMapData j n τ B η D ηloc Bnear)
    (r : J → PatchRead g x j) (V V' : Config g.Y n)
    (h : ∀ Y ∈ ball (g.index x) j, V Y = V' Y) :
    evaluation F r V = evaluation F r V' := by
  have he (a : J) : evaluationTerm F r a V = evaluationTerm F r a V' := by
    unfold evaluationTerm
    congr 1
    funext p
    exact h _ ((r a).in_ball p)
  have h₀ : V (g.index x) = V' (g.index x) :=
    h _ (mem_ball_of_dist_le _ _ _ (by simp [siteDist]))
  unfold evaluation normalizedAvg
  have hsum : averageSpin (evaluationTerm F r) V = averageSpin (evaluationTerm F r) V' := by
    simp only [averageSpin, he]
  by_cases hz : averageSpin (evaluationTerm F r) V = 0
  · rw [dite_eq_right (not_not_intro hz), dite_eq_right (not_not_intro (hsum ▸ hz))]
    exact h₀
  · rw [dite_eq_left hz, dite_eq_left (hsum ▸ hz)]
    apply Subtype.ext
    exact congrArg hat hsum

theorem evaluation_equivariant (F : J → PatchMapData j n τ B η D ηloc Bnear)
    (r : J → PatchRead g x j) (V : Config g.Y n) (hV : V ∈ chart (8 * τ))
    (a : Amb n ≃ₗᵢ[ℝ] Amb n) (hnear : Bnear * τ ≤ 1 / 2) :
    evaluation F r (rotConfig a V) = rotSpin a (evaluation F r V) := by
  have he (b : J) : evaluationTerm F r b (rotConfig a V) =
      rotSpin a (evaluationTerm F r b V) :=
    (F b).equivariant _ ((r b).chart V hV) a
  have hsum : averageSpin (evaluationTerm F r) (rotConfig a V) =
      a (averageSpin (evaluationTerm F r) V) := by
    unfold averageSpin
    simp [he, rotSpin, map_sum, map_smul]
  have hne : averageSpin (evaluationTerm F r) V ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith [evaluation_average_half F r hnear V hV])
  have hne' : averageSpin (evaluationTerm F r) (rotConfig a V) ≠ 0 := by
    rw [hsum]
    exact fun h => hne (a.injective (by simpa using h))
  unfold evaluation normalizedAvg
  rw [dite_eq_left hne', dite_eq_left hne]
  apply Subtype.ext
  change hat (averageSpin (evaluationTerm F r) (rotConfig a V)) =
    a (hat (averageSpin (evaluationTerm F r) V))
  rw [hsum, hat_rotate]

theorem evaluation_locality (F : J → PatchMapData j n τ B η D ηloc Bnear)
    (r : J → PatchRead g x j) (hnear : Bnear * τ ≤ 1 / 2)
    (V V' : Config g.Y n) (hV : V ∈ chart (4 * τ)) (hV' : V' ∈ chart (4 * τ))
    (l : ℕ) (hl : D ≤ (l : ℝ)) (hτ : 0 < τ)
    (h : ∀ Y, siteDist (g.index x) Y ≤ l → V Y = V' Y) :
    ‖(evaluation F r V : Amb n) - evaluation F r V'‖ ≤ 2 * D * Real.exp (-ηloc * l) := by
  have he (a : J) :
      ‖(evaluationTerm F r a V : Amb n) - evaluationTerm F r a V'‖ ≤
        D * Real.exp (-ηloc * l) := by
    apply (F a).locality _ ((r a).chart V hV) _ ((r a).chart V' hV') l hl
    intro p hp
    exact h _ (by rw [(r a).radial]; exact hp)
  have hV8 : V ∈ chart (8 * τ) := fun e => (hV e).trans (by linarith)
  have hV8' : V' ∈ chart (8 * τ) := fun e => (hV' e).trans (by linarith)
  have hh := evaluation_average_half F r hnear V hV8
  have hh' := evaluation_average_half F r hnear V' hV8'
  have hne : averageSpin (evaluationTerm F r) V ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hne' : averageSpin (evaluationTerm F r) V' ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  unfold evaluation normalizedAvg
  rw [dite_eq_left hne, dite_eq_left hne']
  change ‖hat (averageSpin (evaluationTerm F r) V) -
    hat (averageSpin (evaluationTerm F r) V')‖ ≤ _
  refine (hat_lipschitz_half _ _ hh hh').trans ?_
  have hcard : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : ‖averageSpin (evaluationTerm F r) V - averageSpin (evaluationTerm F r) V'‖ ≤
      D * Real.exp (-ηloc * l) := by
    unfold averageSpin
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hcard.le)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard.le)).trans ?_
    have hc : (∑ a : J, ‖(evaluationTerm F r a V : Amb n) - evaluationTerm F r a V'‖) ≤
        (Fintype.card J : ℝ) * (D * Real.exp (-ηloc * l)) := by
      calc
        _ ≤ ∑ _a : J, D * Real.exp (-ηloc * l) := Finset.sum_le_sum fun a _ => he a
        _ = _ := by simp
    exact (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hcard.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul])
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2)

private theorem read_fibre_sum (r : PatchRead g x j) (a : ℝ) (Y : g.Y) :
    ∑ p ∈ Finset.univ.filter (fun p => r.f p = Y), Real.exp (-a * siteDist 0 p) ≤
      Real.exp (-a * siteDist (g.index x) Y) := by
  classical
  by_cases h : ∃ p, r.f p = Y
  · obtain ⟨p, hp⟩ := h
    have he : Finset.univ.filter (fun p' => r.f p' = Y) = {p} := by
      ext p'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [← hp, r.injective.eq_iff]
    rw [he, Finset.sum_singleton, ← hp, r.radial]
  · have he : Finset.univ.filter (fun p' => r.f p' = Y) = ∅ := by
      ext p'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hp => h ⟨p', hp⟩
    rw [he, Finset.sum_empty]
    positivity

theorem evaluation_weighted_jets (F : J → PatchMapData j n τ B η D ηloc Bnear)
    (r : J → PatchRead g x j) (hnear : Bnear * τ ≤ 1 / 2)
    (V : Config g.Y n) (hV : V ∈ chart (8 * τ)) {m : ℕ} (hm : 0 < m)
    (C Cout a : ℝ) (hC : 0 ≤ C) (hCout : 0 ≤ Cout) (ha : 0 ≤ a)
    (hout : ∀ v : Amb n, (1 / 2 : ℝ) ≤ ‖v‖ → ‖v‖ ≤ 1 →
      ∀ k : ℕ, k ≤ m → ‖iteratedFDeriv ℝ k hat v‖ ≤ Cout)
    (hinner : ∀ b : J, ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ∀ (I : Fin k → Patch j) (v : Fin k → Amb n), (∀ i, ‖v i‖ ≤ 1) →
        ‖jet (fun q => ((F b).F q : Amb n)) (V ∘ (r b).f) I v‖ ≤
          C * ∏ i, Real.exp (-a * siteDist 0 (I i)))
    (I : Fin m → g.Y) (v : Fin m → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖jet (fun V => (evaluation F r V : Amb n)) V I v‖ ≤
      Fintype.card (OrderedFinpartition m) * Cout * (max 1 C) ^ m *
        Real.exp (-(a / 2) * diameter (Fin.cons (g.index x) I)) := by
  have hsmooth (b : J) : ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun V => (evaluationTerm F r b V : Amb n)))
      (ambientChart (chart (8 * τ))) :=
    smooth_pullback (r b).f (fun q => ((F b).F q : Amb n))
      (patchChart _) (chart _) (isOpen_patchChart _) (isOpen_chart _)
      (F b).smooth (fun V hV => (r b).chart V hV)
  have hne (V : Config g.Y n) (hV : V ∈ chart (8 * τ)) :
      averageSpin (evaluationTerm F r) V ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith [evaluation_average_half F r hnear V hV])
  have hterm : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ (I : Fin k → g.Y) (v : Fin k → Amb n),
      (∀ i, ‖v i‖ ≤ 1) → ∀ b : J, ‖jet (fun V => (evaluationTerm F r b V : Amb n)) V I v‖ ≤
        C * ∏ i, Real.exp (-a * siteDist (g.index x) (I i)) := by
    intro k hk hk' I v hv b
    refine (jet_pullback_product (r b).f (fun q => ((F b).F q : Amb n))
      (patchChart _) (isOpen_patchChart _) (F b).smooth V ((r b).chart V hV)
      I v C (fun p => Real.exp (-a * siteDist 0 p))
      (fun I _ => hinner b k hk hk' I v hv)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC
    exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
      (fun i _ => read_fibre_sum (r b) a (I i))
  have h := normalizedAvg_jet_weighted (evaluationTerm F r) (fun V => V (g.index x)) (chart (8 * τ))
    (isOpen_chart _) hsmooth hne V hV hm C Cout hC hCout
    (fun Y => Real.exp (-a * siteDist (g.index x) Y)) (fun _ => by positivity)
    (fun k _ hk => hout _ (evaluation_average_half F r hnear V hV)
      (norm_averageSpin_le _ _) k hk) hterm I v hv
  refine h.trans ?_
  rw [← Real.exp_sum, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  have hd : (diameter (Fin.cons (g.index x) I) : ℝ) ≤
      2 * ∑ i, (siteDist (g.index x) (I i) : ℝ) := by
    exact_mod_cast diameter_cons_le_twice_sum (g.index x) I
  nlinarith

theorem evaluation_low_jet_uniform (n : ℕ) (B η : ℝ)
    (hB : 0 < B) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) (x : g.X) (j : ℕ)
      (τ D ηloc Bnear : ℝ) (J : Type) [Fintype J] [Nonempty J]
      (F : J → PatchMapData j n τ B η D ηloc Bnear)
      (r : J → PatchRead g x j), Bnear * τ ≤ 1 / 2 →
      ∀ V ∈ chart (8 * τ), ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ∀ (I : Fin m → g.Y) (v : Fin m → Amb n), (∀ i, ‖v i‖ ≤ 1) →
      ‖jet (fun V => (evaluation F r V : Amb n)) V I v‖ ≤
        C * Real.exp (-(η / 6) * diameter (Fin.cons (g.index x) I)) := by
  obtain ⟨Cout, hCout, hout⟩ := hat_outer_bound n 3
  let cardBound : ℝ := 1 + ∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ)
  have hcard : 0 < cardBound := by dsimp [cardBound]; positivity
  refine ⟨cardBound * Cout * (max 1 B) ^ 3, by positivity, ?_⟩
  intro g x j τ D ηloc Bnear J _ _ F r hn V hV m hm hm' I v hv
  have hinner (b : J) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ m)
      (I : Fin k → Patch j) (v : Fin k → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) :
      ‖jet (fun q => ((F b).F q : Amb n)) (V ∘ (r b).f) I v‖ ≤
        B * ∏ i, Real.exp (-(η / 3) * siteDist 0 (I i)) := by
    refine ((F b).jets _ ((r b).chart V hV) k hk (hk'.trans hm') I v hv).trans ?_
    apply mul_le_mul_of_nonneg_left _ hB.le
    rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
    have hs := sum_dist_le_card_diameter 0 I
    have hs' : (∑ i, (siteDist 0 (I i) : ℝ)) ≤ 3 * diameter (Fin.cons 0 I) := by
      exact_mod_cast hs.trans (Nat.mul_le_mul_right _ (hk'.trans hm'))
    nlinarith
  have h := evaluation_weighted_jets F r hn V hV (by omega : 0 < m) B Cout (η / 3)
    hB.le hCout.le (by positivity)
    (fun w hw hw' k hk => hout w hw hw' k (hk.trans hm')) hinner I v hv
  refine h.trans ?_
  have hmcard : (Fintype.card (OrderedFinpartition m) : ℝ) ≤ cardBound := by
    have hh := Finset.single_le_sum (f := fun m => (Fintype.card (OrderedFinpartition m) : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (show m < 4 by omega))
    dsimp [cardBound]
    linarith
  rw [show η / 3 / 2 = η / 6 by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_right hmcard hCout.le
  · exact pow_le_pow_right₀ (le_max_left _ _) hm'
  · positivity
  · positivity

theorem evaluation_high_jet_uniform (n j : ℕ) (a : ℝ) (ha : 0 < a)
    (A : ℕ → ℝ) (hA : ∀ m, 0 < A m) :
    ∃ Ader : ℕ → ℝ, (∀ m, 0 < Ader m) ∧
      ∀ (g : Grid) (x : g.X) (τ B η D ηloc Bnear : ℝ) (J : Type) [Fintype J] [Nonempty J]
      (F : J → PatchMapData j n τ B η D ηloc Bnear) (r : J → PatchRead g x j),
      0 < τ → Bnear * τ ≤ 1 / 2 →
      (∀ b (q : Config (Patch j) n), q ∈ patchClosedChart (4 * τ) → ∀ m : ℕ,
        ‖iteratedFDeriv ℝ m (normalizedExtension (fun q => ((F b).F q : Amb n)))
          (fun x => (q x : Amb n))‖ ≤ A m) →
      ∀ V ∈ chart (4 * τ), ∀ m : ℕ, 0 < m →
      ∀ (I : Fin m → g.Y) (v : Fin m → Amb n), (∀ i, ‖v i‖ ≤ 1) →
      ‖jet (fun V => (evaluation F r V : Amb n)) V I v‖ ≤
        Ader m * Real.exp (-(a / 2) * diameter (Fin.cons (g.index x) I)) := by
  choose Cout hCout hout using fun m => hat_outer_bound n m
  let C (m : ℕ) : ℝ := 1 + ∑ k ∈ Finset.range (m + 1),
    A k * Real.exp (a * (2 * j) * k)
  have hC (m : ℕ) : 0 < C m := by
    dsimp [C]
    exact add_pos_of_pos_of_nonneg (by norm_num)
      (Finset.sum_nonneg fun k _ => mul_nonneg (hA k).le (Real.exp_nonneg _))
  refine ⟨fun m => 1 + Fintype.card (OrderedFinpartition m) * Cout m *
      (max 1 (C m)) ^ m, fun m => by have := hCout m; positivity, ?_⟩
  intro g x τ B η D ηloc Bnear J _ _ F r hτ hn hh V hV m hm I v hv
  have hV8 : V ∈ chart (8 * τ) := fun e => (hV e).trans (by linarith)
  have hinner (b : J) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ m)
      (I : Fin k → Patch j) (v : Fin k → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) :
      ‖jet (fun q => ((F b).F q : Amb n)) (V ∘ (r b).f) I v‖ ≤
        C m * ∏ i, Real.exp (-a * siteDist 0 (I i)) := by
    have hq : V ∘ (r b).f ∈ patchClosedChart (4 * τ) :=
      fun p p' hp => ((r b).chart V hV p p' hp).le
    have hjet : ‖jet (fun q => ((F b).F q : Amb n)) (V ∘ (r b).f) I v‖ ≤ A k := by
      unfold jet
      have h := ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le (hh b _ hq k)
        (fun i => (show ‖(Pi.single (I i) (v i) : Patch j → Amb n)‖ ≤ (1 : ℝ) by
          simpa [Pi.norm_single] using hv i))
      simpa using h
    have hprod : Real.exp (-(a * (2 * j) * k)) ≤
        ∏ i, Real.exp (-a * siteDist 0 (I i)) := by
      rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
      have hd : ∑ i, (siteDist 0 (I i) : ℝ) ≤ (2 * (j : ℝ)) * k := by
        calc
          _ ≤ ∑ _i : Fin k, (2 * (j : ℝ)) := Finset.sum_le_sum
            fun i _ => by exact_mod_cast patch_radius_bound (I i)
          _ = _ := by simp [mul_comm]
      nlinarith
    have hcoeff : A k * Real.exp (a * (2 * j) * k) ≤ C m := by
      have hle := Finset.single_le_sum (f := fun k => A k * Real.exp (a * (2 * j) * k))
        (fun k _ => mul_nonneg (hA k).le (Real.exp_nonneg _))
        (Finset.mem_range.mpr (show k < m + 1 by omega))
      exact hle.trans (le_add_of_nonneg_left (by norm_num))
    refine hjet.trans ?_
    calc
      _ = (A k * Real.exp (a * (2 * j) * k)) * Real.exp (-(a * (2 * j) * k)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ C m * ∏ i, Real.exp (-a * siteDist 0 (I i)) :=
        mul_le_mul hcoeff hprod (Real.exp_nonneg _) (hC m).le
  refine (evaluation_weighted_jets F r hn V hV8 hm (C m) (Cout m) a (hC m).le
    (hCout m).le ha.le (hout m) hinner I v hv).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)

end SigmaModel.CompactLocalCentres

