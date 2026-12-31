module

public import SigmaModel.Proofs.Stiff.SpinLiftDifference.States

/-!
# The change of the composed jets at a label far from the changed set

`SpinLiftDifference` (P2:L2684–2691). The chain rule at both fields, and the comparison of each
of its terms through the middle state.
-/

@[expose] public section

namespace SigmaModel.SpinLiftDifference

open SigmaModel.Compact SigmaModel.Stiff

variable {g : Grid} {d m : ℕ}

/-- The chain rule for the composed jet, expanded over the labels. -/
theorem conditionalJet_eq_sum (D : ConditionalData g d) {V : Config g.Y (d+1)}
    {E : Stiff.Frame d g.X} (h : Base D V E) (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1)
    {F : Config g.X (d+1) × Config g.Y (d+1) → ℝ} {X Y rate : ℝ}
    (hF : FieldControl D.tests.τ F X Y rate) (z : EuclidCoords g.X d)
    (hq : ∀ x, ‖D.q V E z x‖ = 1) (st : Config g.X (d+1) × Config g.Y (d+1))
    (hst : st ∈ stateDomain g d D.tests.τ)
    (hamb : amb st = innerMap D V E (fun Y => (V Y : Amb (d+1)), z))
    (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1)) :
    conditionalJet (D.spinLift V E F) V z I v =
      ∑ c : OrderedFinpartition m, ∑ J : Fin c.length → g.X ⊕ g.Y,
        outerJet F (amb st) J fun t => blockJet I v D V E z (c.emb t) (J t) := by
  set p₀ : (g.Y → Amb (d+1)) × EuclidCoords g.X d := (fun Y => (V Y : Amb (d+1)), z) with hp₀
  have hm : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hinner : ContDiffAt ℝ m (innerMap D V E) p₀ :=
    (innerMap_contDiffAt D hτ hτ1 V E h.mem).of_le hm
  have houter : ContDiffAt ℝ m (outerFun F) (innerMap D V E p₀) := by
    rw [← hamb]
    exact (outerFun_contDiffAt hF (amb_mem hst)).of_le hm
  have h1 : conditionalJet (D.spinLift V E F) V z I v =
      iteratedFDeriv ℝ m (outerFun F ∘ innerMap D V E) p₀ (mixedDir I v) := by
    have he := h.spinLift_eventuallyEq hτ hτ1 F z hq
    rw [← (he.iteratedFDeriv ℝ m).eq_of_nhds]
    unfold conditionalJet
    congr 1
  rw [h1, iteratedFDeriv_comp houter hinner le_rfl]
  simp only [FormalMultilinearSeries.taylorComp, _root_.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← hamb]
  exact multilinear_sum_single _ _

/-- The cost of the cutoff over all directions is at most `cutLoss`. -/
theorem prod_cost_le {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (z : EuclidCoords g.X d)
    (I : Fin m → g.X ⊕ g.Y) : ∏ i, cost I τ z i ≤ cutLoss τ z I := by
  classical
  have hinv : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).mpr hτ1
  have h0 (i : Fin m) : 0 ≤ cost I τ z i := zero_le_one.trans (one_le_cost I hτ hτ1 z i)
  unfold cutLoss
  split
  · have h : ∏ i, cost I τ z i ≤ ∏ _i : Fin m, τ⁻¹ := by
      refine Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => ?_
      unfold cost fineCost
      cases I i with
      | inl x =>
        simp only [Sum.elim_inl]
        split
        · exact hinv
        · exact le_rfl
      | inr Y => exact hinv
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow] at h
  · rename_i h
    refine le_of_eq (Finset.prod_eq_one fun i _ => ?_)
    unfold cost fineCost
    cases hI : I i with
    | inl x =>
      simp only [Sum.elim_inl]
      split
      · rfl
      · rename_i hx
        exact (h ⟨x, ⟨i, hI⟩, not_lt.mp hx⟩).elim
    | inr Y => rfl

theorem cutLoss_nonneg {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (z : EuclidCoords g.X d)
    (I : Fin m → g.X ⊕ g.Y) : 0 ≤ cutLoss τ z I :=
  (Finset.prod_nonneg fun i _ => zero_le_one.trans (one_le_cost I hτ hτ1 z i)).trans
    (prod_cost_le hτ hτ1 z I)

theorem prod_prod_cost (c : OrderedFinpartition m) (f : Fin m → ℝ) :
    ∏ t, ∏ j, f (c.emb t j) = ∏ i, f i := by
  rw [← Equiv.prod_comp c.equivSigma f, Fintype.prod_sigma]
  rfl

/-- The last step of one term, in abstract form. -/
private theorem combine {X Y k e E S Cs L N P Q R : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hk : k ≤ 7)
    (he : 0 ≤ e) (hE : 0 ≤ E) (hS : 0 ≤ S) (hCs : 0 ≤ Cs) (hQ : 0 ≤ Q) (hP : P ≤ R * L)
    (hQP : Q = P) :
    (X * k * e + (Y * E + 2 * X) * e + X * 256 * S * (2 * Cs * e)) * Q ≤
      (9 + E + 512 * S * Cs) * R * (X + Y) * L * e + N * 0 := by
  have h1 : X * k + (Y * E + 2 * X) + X * (512 * S * Cs) ≤
      (9 + E + 512 * S * Cs) * (X + Y) := by
    have h2 := mul_le_mul_of_nonneg_left hk hX
    have h3 : 0 ≤ X * E := mul_nonneg hX hE
    have h4 : 0 ≤ Y * (512 * S * Cs) :=
      mul_nonneg hY (mul_nonneg (mul_nonneg (by norm_num) hS) hCs)
    linarith
  have h5 : X * k * e + (Y * E + 2 * X) * e + X * 256 * S * (2 * Cs * e) =
      (X * k + (Y * E + 2 * X) + X * (512 * S * Cs)) * e := by ring
  have h6 : 0 ≤ (9 + E + 512 * S * Cs) * (X + Y) * e :=
    mul_nonneg (mul_nonneg (add_nonneg (add_nonneg (by norm_num) hE)
      (mul_nonneg (mul_nonneg (by norm_num) hS) hCs)) (add_nonneg hX hY)) he
  rw [h5, mul_zero, add_zero]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 he) hQ).trans ?_
  refine (mul_le_mul_of_nonneg_left (hQP.le.trans hP) h6).trans_eq ?_
  ring

namespace Pair

variable (P : Pair g d)

/-- The bound of the inner derivatives. -/
noncomputable def innerBound : ℝ := ((d : ℝ)+1) * P.K * P.C + 1

/-- The bound of the sum of one weight. -/
noncomputable def weightBound : ℝ := (g.L + 1 : ℝ)^2 * P.S + 2

theorem one_le_innerBound : 1 ≤ P.innerBound := by
  have h1 : 0 ≤ P.K := zero_le_one.trans P.K_one
  have h2 := P.frames.nonneg
  exact le_add_of_nonneg_left (by positivity)

theorem one_le_weightBound : 1 ≤ P.weightBound := by
  have : NeZero g.coarse := g.coarse_pos
  have hS0 : 0 ≤ P.S := (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _).trans (P.sum_weight 0)
  have : 0 ≤ (g.L + 1 : ℝ)^2 * P.S := mul_nonneg (sq_nonneg _) hS0
  unfold weightBound
  linarith

/-- One term of the chain rule at the two fields. -/
theorem term_bound (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1))
    (hv : ∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) (hm : 1 ≤ m) (hm7 : m ≤ 7) (i : Fin m)
    (hr : 0 < changedDist P.V₀ P.V₁ (blockLabel g (I i)))
    (hsmall : 16 * P.Cs *
      Real.exp (-P.ρ * (changedDist P.V₀ P.V₁ (blockLabel g (I i)) / 2)) ≤ 1)
    (hdiam : ∀ j, (siteDist (blockLabel g (I i)) (blockLabel g (I j)) : ℝ) ≤
      changedDist P.V₀ P.V₁ (blockLabel g (I i)) / 4)
    {κ : ℝ} (hκρ : κ ≤ P.ρ / 16) (hκr : κ ≤ P.rate / 4) (c : OrderedFinpartition m) :
    |(∑ J : Fin c.length → g.X ⊕ g.Y, outerJet P.F (amb (P.spins₁, P.V₁)) J
          fun t => blockJet I v P.D P.V₁ P.E₁ P.z (c.emb t) (J t)) -
        ∑ J : Fin c.length → g.X ⊕ g.Y, outerJet P.F (amb (P.spins₀, P.V₀)) J
          fun t => blockJet I v P.D P.V₀ P.E₀ P.z (c.emb t) (J t)| ≤
      (9 + Real.exp P.rate + 512 * ((g.L + 1 : ℝ)^2 * P.S') * P.Cs) *
        (P.innerBound * P.weightBound)^7 * (P.X + P.Y) * cutLoss P.D.tests.τ P.z I *
        Real.exp (-κ * changedDist P.V₀ P.V₁ (blockLabel g (I i))) := by
  have hρ := P.ρ_nonneg
  have hX := P.X_nonneg
  have hY := P.Y_nonneg
  have hr0 : 0 ≤ changedDist P.V₀ P.V₁ (blockLabel g (I i)) := hr.le
  have hM1 := P.one_le_innerBound
  have hM0 : 0 ≤ P.innerBound := zero_le_one.trans hM1
  have hN1 := P.one_le_weightBound
  have hk1 : 1 ≤ c.length := c.length_pos (by omega)
  have hk7 : c.length ≤ 7 := c.length_le.trans hm7
  have he0 := Real.exp_nonneg (-κ * changedDist P.V₀ P.V₁ (blockLabel g (I i)))
  have hcst1 (t : Fin c.length) : 1 ≤ ∏ j, cost I P.D.tests.τ P.z (c.emb t j) := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin (c.partSize t) => (1 : ℝ))
      (g := fun j => cost I P.D.tests.τ P.z (c.emb t j)) (fun _ _ => zero_le_one)
      fun j _ => one_le_cost I P.τ_pos P.τ_le P.z _
    simpa using h
  have hMc (t : Fin c.length) :
      0 ≤ P.innerBound * ∏ j, cost I P.D.tests.τ P.z (c.emb t j) :=
    mul_nonneg hM0 (zero_le_one.trans (hcst1 t))
  obtain ⟨b, hb⟩ : ∃ b : Fin c.length → g.X ⊕ g.Y → ℝ, ∀ t a, b t a =
      P.innerBound * (∏ j, cost I P.D.tests.τ P.z (c.emb t j)) *
        blockWeight I (P.ρ/4) (c.emb t) a := ⟨_, fun _ _ => rfl⟩
  have hb0 (t a) : 0 ≤ b t a := by
    rw [hb]
    exact mul_nonneg (hMc t) (blockWeight_nonneg I _ _ _)
  have hblock (t : Fin c.length) (a : g.X ⊕ g.Y) :
      ‖blockJet I v P.D P.V₀ P.E₀ P.z (c.emb t) a‖ ≤
          P.innerBound * (∏ j, cost I P.D.tests.τ P.z (c.emb t j)) *
            blockWeight I P.ρ (c.emb t) a ∧
        ‖blockJet I v P.D P.V₁ P.E₁ P.z (c.emb t) a‖ ≤
          P.innerBound * (∏ j, cost I P.D.tests.τ P.z (c.emb t j)) *
            blockWeight I P.ρ (c.emb t) a ∧
        ‖blockJet I v P.D P.V₁ P.E₁ P.z (c.emb t) a -
            blockJet I v P.D P.V₀ P.E₀ P.z (c.emb t) a‖ ≤
          P.innerBound * (∏ j, cost I P.D.tests.τ P.z (c.emb t j)) *
              blockWeight I P.ρ (c.emb t) a *
            Real.exp (-P.ρ * changedDist P.V₀ P.V₁ (blockLabel g a)) :=
    blockJet_bound I v P.D (C := P.C) (ρ := P.ρ) P.K_one P.fine P.τ_pos P.τ_le hv P.base₀
      P.base₁ P.frames (c.emb t) (c.partSize_pos t) ((c.partSize_le t).trans (by omega)) P.z a
  have hmono (t : Fin c.length) (a : g.X ⊕ g.Y) :
      P.innerBound * (∏ j, cost I P.D.tests.τ P.z (c.emb t j)) *
        blockWeight I P.ρ (c.emb t) a ≤ b t a := by
    rw [hb]
    exact mul_le_mul_of_nonneg_left (blockWeight_mono I _ (by linarith) _) (hMc t)
  have ha₀ (t a) : ‖blockJet I v P.D P.V₀ P.E₀ P.z (c.emb t) a‖ ≤ b t a :=
    (hblock t a).1.trans (hmono t a)
  have ha₁ (t a) : ‖blockJet I v P.D P.V₁ P.E₁ P.z (c.emb t) a‖ ≤ b t a :=
    (hblock t a).2.1.trans (hmono t a)
  have hd (t a) : ‖blockJet I v P.D P.V₁ P.E₁ P.z (c.emb t) a -
      blockJet I v P.D P.V₀ P.E₀ P.z (c.emb t) a‖ ≤
      Real.exp (-κ * changedDist P.V₀ P.V₁ (blockLabel g (I i))) * b t a := by
    refine (hblock t a).2.2.trans ?_
    have h := blockWeight_changed I (c.emb t) (c.partSize_pos t) (κ := κ) hρ hr0
      (by linarith) (changedDist P.V₀ P.V₁) (blockLabel g (I i)) (P.changed_le _)
      (changedDist_nonneg _ _) (fun j => hdiam _) a
    refine le_of_eq_of_le (mul_assoc _ _ _) ((mul_le_mul_of_nonneg_left h (hMc t)).trans_eq ?_)
    rw [hb]
    exact mul_left_comm _ _ _
  obtain ⟨t0, k0, hk0⟩ : ∃ t0, ∃ k0, c.emb t0 k0 = i := by
    obtain ⟨t0, ht0⟩ := c.cover i
    exact ⟨t0, ht0⟩
  have hB (J : Fin c.length → g.X ⊕ g.Y) :
      |outerJet P.F (amb (P.spins₁, P.V₁)) J
            (fun t => blockJet I v P.D P.V₀ P.E₀ P.z (c.emb t) (J t)) -
          outerJet P.F (amb (P.middle (blockLabel g (I i)))) J
            (fun t => blockJet I v P.D P.V₀ P.E₀ P.z (c.emb t) (J t))| ≤
        (P.Y * Real.exp P.rate + 2 * P.X) *
          Real.exp (-κ * changedDist P.V₀ P.V₁ (blockLabel g (I i))) * ∏ t, b t (J t) := by
    refine P.near_bound _ hr hsmall hκr hk1 hk7 J t0 _ (fun t => b t (J t))
      (fun t => ha₀ _ _) ?_
    by_cases hw : blockWeight I P.ρ (c.emb t0) (J t0) = 0
    · refine Or.inl (norm_le_zero_iff.mp ?_)
      have h := (hblock t0 (J t0)).1
      rwa [hw, mul_zero] at h
    refine Or.inr ?_
    by_cases hnear : (siteDist (blockLabel g (J t0)) (blockLabel g (I i)) : ℝ) ≤
        changedDist P.V₀ P.V₁ (blockLabel g (I i)) / 4
    · exact Or.inl hnear
    refine Or.inr ?_
    have hfar := blockWeight_far I (c.emb t0) (κ := κ) hρ hr0 (by linarith) (blockLabel g (I i))
      k0 (by rw [hk0]) (J t0) (not_le.mp hnear)
    refine (hblock t0 (J t0)).1.trans ?_
    refine (mul_le_mul_of_nonneg_left hfar (hMc t0)).trans_eq ?_
    rw [hb]
    exact mul_left_comm _ _ _
  have hS'0 : 0 ≤ P.S' := by
    have : NeZero g.coarse := g.coarse_pos
    exact (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _).trans (P.sum_rate 0)
  have hS₁0 : 0 ≤ (g.L + 1 : ℝ)^2 * P.S' := mul_nonneg (sq_nonneg _) hS'0
  have hCs := P.Cs_nonneg
  have hγ0 : 0 ≤ P.X * 256 * ((g.L + 1 : ℝ)^2 * P.S') *
      (2 * P.Cs * Real.exp (-κ * changedDist P.V₀ P.V₁ (blockLabel g (I i)))) :=
    mul_nonneg (mul_nonneg (mul_nonneg hX (by norm_num)) hS₁0)
      (mul_nonneg (mul_nonneg zero_le_two hCs) he0)
  have hA (J : Fin c.length → g.X ⊕ g.Y) (w : Fin c.length → Amb (d+1)) :
      |outerJet P.F (amb (P.spins₁, P.V₁)) J w| ≤ P.X * ∏ t, ‖w t‖ := by
    refine (outerJet_size P.control P.state₁ hk1 (by omega) J w).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hX ?_)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.rate_nonneg) (Nat.cast_nonneg _)
  have hmain := sum_compare (fun J => outerJet P.F (amb (P.spins₁, P.V₁)) J)
    (fun J => outerJet P.F (amb (P.middle (blockLabel g (I i)))) J)
    (fun J => outerJet P.F (amb (P.spins₀, P.V₀)) J)
    (fun t => blockJet I v P.D P.V₁ P.E₁ P.z (c.emb t))
    (fun t => blockJet I v P.D P.V₀ P.E₀ P.z (c.emb t)) b hX hγ0 hb0 ha₁ ha₀ hd hA hB
    (P.arc_bound _ hr hsmall (by linarith) hk1 hk7)
  refine hmain.trans ?_
  have hMN : 1 ≤ P.innerBound * P.weightBound := one_le_mul_of_one_le_of_one_le hM1 hN1
  have hprod : ∏ t, ∑ a, b t a ≤
      (P.innerBound * P.weightBound)^7 * cutLoss P.D.tests.τ P.z I := by
    have h1 (t : Fin c.length) : ∑ a, b t a ≤
        P.innerBound * P.weightBound * ∏ j, cost I P.D.tests.τ P.z (c.emb t j) := by
      have h := mul_le_mul_of_nonneg_left (sum_blockWeight I P.legal (c.emb t) (c.partSize_pos t)
        (σ := P.ρ/4) (S := P.S) (by linarith) P.sum_weight) (hMc t)
      rw [Finset.mul_sum] at h
      simp only [hb]
      exact h.trans_eq (mul_right_comm _ _ _)
    refine (Finset.prod_le_prod₀ (fun t _ => Finset.sum_nonneg fun a _ => hb0 t a)
      fun t _ => h1 t).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_prod_cost c (cost I P.D.tests.τ P.z)]
    exact mul_le_mul (pow_le_pow_right₀ hMN hk7) (prod_cost_le P.τ_pos P.τ_le P.z I)
      (Finset.prod_nonneg fun i _ => zero_le_one.trans (one_le_cost I P.τ_pos P.τ_le P.z i))
      (pow_nonneg (zero_le_one.trans hMN) _)
  have h := combine (X := P.X) (Y := P.Y) (k := c.length)
    (e := Real.exp (-κ * changedDist P.V₀ P.V₁ (blockLabel g (I i)))) (E := Real.exp P.rate)
    (S := (g.L + 1 : ℝ)^2 * P.S') (Cs := P.Cs) (L := cutLoss P.D.tests.τ P.z I) (N := 0)
    (P := ∏ t, ∑ a, b t a) (Q := ∏ t, ∑ a, b t a)
    (R := (P.innerBound * P.weightBound)^7) hX hY (by exact_mod_cast hk7) he0 (Real.exp_nonneg _)
    hS₁0 hCs (Finset.prod_nonneg fun t _ => Finset.sum_nonneg fun a _ => hb0 t a) hprod rfl
  rwa [mul_zero, add_zero] at h

/-- The constant of the far case. -/
noncomputable def farConstant (L d : ℕ) (rate Cs C K S S' : ℝ) : ℝ :=
  (∑ a ∈ Finset.range 8, (Fintype.card (OrderedFinpartition a) : ℝ)) *
    ((9 + Real.exp rate + 512 * ((L + 1 : ℝ)^2 * S') * Cs) *
      ((((d : ℝ)+1) * K * C + 1) * ((L + 1 : ℝ)^2 * S + 2))^7)

/-- The bound at a label far from the changed set. -/
theorem far_case (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1))
    (hv : ∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) (hm : 1 ≤ m) (hm7 : m ≤ 7) (i : Fin m)
    (hr : 0 < changedDist P.V₀ P.V₁ (blockLabel g (I i)))
    (hsmall : 16 * P.Cs *
      Real.exp (-P.ρ * (changedDist P.V₀ P.V₁ (blockLabel g (I i)) / 2)) ≤ 1)
    (hdiam : ∀ j, (siteDist (blockLabel g (I i)) (blockLabel g (I j)) : ℝ) ≤
      changedDist P.V₀ P.V₁ (blockLabel g (I i)) / 4)
    {κ : ℝ} (hκρ : κ ≤ P.ρ / 16) (hκr : κ ≤ P.rate / 4) :
    |conditionalJet (P.D.spinLift P.V₁ P.E₁ P.F) P.V₁ P.z I v -
        conditionalJet (P.D.spinLift P.V₀ P.E₀ P.F) P.V₀ P.z I v| ≤
      farConstant g.L d P.rate P.Cs P.C P.K P.S P.S' * (P.X + P.Y) *
        cutLoss P.D.tests.τ P.z I *
        Real.exp (-κ * changedDist P.V₀ P.V₁ (blockLabel g (I i))) := by
  rw [conditionalJet_eq_sum P.D P.base₁ P.τ_pos P.τ_le P.control P.z P.unit₁ _ P.state₁ P.amb₁,
    conditionalJet_eq_sum P.D P.base₀ P.τ_pos P.τ_le P.control P.z P.unit₀ _ P.state₀ P.amb₀,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun c _ => P.term_bound I v hv hm hm7 i hr hsmall hdiam hκρ hκr
    c).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (OrderedFinpartition m) : ℝ) ≤
      ∑ a ∈ Finset.range 8, (Fintype.card (OrderedFinpartition a) : ℝ) :=
    Finset.single_le_sum (f := fun a => (Fintype.card (OrderedFinpartition a) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
  have h0 : 0 ≤ (9 + Real.exp P.rate + 512 * ((g.L + 1 : ℝ)^2 * P.S') * P.Cs) *
      (P.innerBound * P.weightBound)^7 := by
    have : NeZero g.coarse := g.coarse_pos
    have hS'0 : 0 ≤ P.S' :=
      (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _).trans (P.sum_rate 0)
    refine mul_nonneg (add_nonneg (add_nonneg (by norm_num) (Real.exp_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hS'0)) P.Cs_nonneg))
      (pow_nonneg (mul_nonneg (zero_le_one.trans P.one_le_innerBound)
        (zero_le_one.trans P.one_le_weightBound)) _)
  have hrest : 0 ≤ (9 + Real.exp P.rate + 512 * ((g.L + 1 : ℝ)^2 * P.S') * P.Cs) *
      (P.innerBound * P.weightBound)^7 * (P.X + P.Y) * cutLoss P.D.tests.τ P.z I *
      Real.exp (-κ * changedDist P.V₀ P.V₁ (blockLabel g (I i))) :=
    mul_nonneg (mul_nonneg (mul_nonneg h0 (add_nonneg P.X_nonneg P.Y_nonneg))
      (cutLoss_nonneg P.τ_pos P.τ_le P.z I)) (Real.exp_nonneg _)
  refine (mul_le_mul_of_nonneg_right hcard hrest).trans_eq ?_
  change _ * (_ * (P.X + P.Y) * _ * _) =
    _ * (_ * (P.innerBound * P.weightBound)^7) * (P.X + P.Y) * _ * _
  simp only [mul_assoc]

end Pair

end SigmaModel.SpinLiftDifference
