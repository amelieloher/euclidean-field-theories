module

public import SigmaModel.Proofs.Stiff.Taylor.Quartic
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# ConditionalWallDerivatives: the chain rule for the history term

P2:L2559–2562. The logarithm of the history partition has joint derivatives with exponential
decay in the diameter of their sites. Composed with the spins, whose derivatives decay away
from their own blocks, this keeps the decay in the diameter of the labels of the directions.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.ConditionalWallDerivatives

open SigmaModel.Compact ConditionalTaylor

/-- A multilinear map of a finite product, expanded in the sites of its arguments. -/
theorem norm_le_sum_sites {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin k => ι → F) ℝ) (w : Fin k → ι → F)
    (A : (Fin k → ι) → ℝ)
    (hD : ∀ (κ : Fin k → ι) (u : Fin k → F), (∀ j, ‖u j‖ ≤ 1) →
      ‖D (fun j => Pi.single (κ j) (u j))‖ ≤ A κ) :
    ‖D w‖ ≤ ∑ κ : Fin k → ι, A κ * ∏ j, ‖w j (κ j)‖ := by
  have he : D w = ∑ κ : Fin k → ι, D (fun j => Pi.single (κ j) (w j (κ j))) := by
    conv_lhs => rw [show w = fun j => ∑ c, Pi.single c (w j c) from
      funext fun j => (Finset.univ_sum_single (w j)).symm]
    exact D.map_sum (fun j c => Pi.single c (w j c))
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ _ => ?_)
  set u : Fin k → F := fun j => ‖w j (κ j)‖⁻¹ • w j (κ j) with hu
  have hu1 : ∀ j, ‖u j‖ ≤ 1 := by
    intro j
    rw [hu]
    simp only [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hwu : (fun j => (Pi.single (κ j) (w j (κ j)) : ι → F)) =
      fun j => ‖w j (κ j)‖ • (Pi.single (κ j) (u j) : ι → F) := by
    funext j
    rw [← Pi.single_smul]
    congr 1
    rw [hu]
    by_cases h : ‖w j (κ j)‖ = 0
    · rw [norm_eq_zero] at h
      simp [h]
    · rw [smul_inv_smul₀ h]
  rw [hwu, D.map_smul_univ, norm_smul, Real.norm_of_nonneg
    (Finset.prod_nonneg fun _ _ => norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hD κ u hu1) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- The diameter of labels read near the sites `ℓ ∘ κ`. -/
theorem diameter_le_blocks {R a k : ℕ} [NeZero R] (lab : Fin a → Site R R)
    (c : OrderedFinpartition a) (y : Fin k → Site R R) (hk : k = c.length)
    (r : Fin k → ℝ) (hr : ∀ j, 0 ≤ r j)
    (h : ∀ j (i : Fin (c.partSize (Fin.cast hk j))),
      (siteDist (y j) (lab (c.emb (Fin.cast hk j) i)) : ℝ) ≤ r j) :
    (diameter lab : ℝ) ≤ diameter y + 2 * ∑ j, r j := by
  subst hk
  have hpt : ∀ i : Fin a, ∃ j, (siteDist (y j) (lab i) : ℝ) ≤ r j := by
    intro i
    refine ⟨c.index i, ?_⟩
    have := h (c.index i) (c.invEmbedding i)
    simpa only [Fin.cast_eq_self, c.emb_invEmbedding] using this
  have hsum : 0 ≤ ∑ j, r j := Finset.sum_nonneg fun j _ => hr j
  have h2 : ∀ i i', (siteDist (lab i) (lab i') : ℝ) ≤ diameter y + 2 * ∑ j, r j := by
    intro i i'
    obtain ⟨j, hj⟩ := hpt i
    obtain ⟨j', hj'⟩ := hpt i'
    have t1 := Bg.PathGeometry.dist_triangle (lab i) (y j) (lab i')
    have t2 := Bg.PathGeometry.dist_triangle (y j) (y j') (lab i')
    have t3 := ConditionalTaylor.siteDist_le_diameter y j j'
    rw [Bg.PathGeometry.dist_comm (lab i) (y j)] at t1
    have h1 : siteDist (lab i) (lab i') ≤
        siteDist (y j) (lab i) + (diameter y + siteDist (y j') (lab i')) := by omega
    have h1' : (siteDist (lab i) (lab i') : ℝ) ≤
        siteDist (y j) (lab i) + (diameter y + siteDist (y j') (lab i')) := by
      exact_mod_cast h1
    have s1 := Finset.single_le_sum (f := r) (fun j _ => hr j) (Finset.mem_univ j)
    have s2 := Finset.single_le_sum (f := r) (fun j _ => hr j) (Finset.mem_univ j')
    linarith
  have h3 : 0 ≤ (diameter y : ℝ) + 2 * ∑ j, r j :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two hsum)
  have h4 : diameter lab ≤ ⌊(diameter y : ℝ) + 2 * ∑ j, r j⌋₊ := by
    unfold diameter
    refine ciSup_le' fun i => ciSup_le' fun i' => ?_
    exact Nat.le_floor (h2 i i')
  exact (Nat.cast_le.mpr h4).trans (Nat.floor_le h3)

/-- The chain rule with block decay, for one partition of the directions. -/
theorem partition_bound {R a : ℕ} [NeZero R] {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ℓ : ι → Site R R) (lab : Fin a → Site R R)
    (c : OrderedFinpartition a)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin c.length => ι → F) ℝ)
    (w : Fin c.length → ι → F) {A vh r κ S C : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hκ0 : 0 ≤ κ) (hκv : κ ≤ vh) (hκr : 4 * κ ≤ r) (hC : 0 ≤ C)
    (hS : ∀ y, ∑ i, Real.exp (-(r/2) * siteDist (ℓ i) y) ≤ S)
    (hD : ∀ (s : Fin c.length → ι) (u : Fin c.length → F), (∀ j, ‖u j‖ ≤ 1) →
      ‖D (fun j => Pi.single (s j) (u j))‖ ≤ A * Real.exp (-vh * diameter (ℓ ∘ s)))
    (ρ : Fin c.length → ι → ℝ) (hρ : ∀ j i, 0 ≤ ρ j i)
    (hρl : ∀ j i (p : Fin (c.partSize j)), (siteDist (ℓ i) (lab (c.emb j p)) : ℝ) ≤ ρ j i)
    (hw : ∀ j i, ‖w j i‖ ≤ C * Real.exp (-r * ρ j i)) :
    ‖D w‖ ≤ A * Real.exp (-κ * diameter lab) * (C * S)^c.length := by
  have hr2 : 0 ≤ r/2 := by linarith
  refine (norm_le_sum_sites D w _ hD).trans ?_
  have hterm : ∀ s : Fin c.length → ι,
      (A * Real.exp (-vh * diameter (ℓ ∘ s))) * ∏ j, ‖w j (s j)‖ ≤
        A * Real.exp (-κ * diameter lab) *
          ∏ j, C * Real.exp (-(r/2) * siteDist (ℓ (s j)) (lab (c.emb j
            ⟨0, c.partSize_pos j⟩))) := by
    intro s
    have h1 : ∏ j, ‖w j (s j)‖ ≤ ∏ j, C * Real.exp (-r * ρ j (s j)) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hw j (s j)
    have h2 := diameter_le_blocks lab c (ℓ ∘ s) rfl (fun j => ρ j (s j))
      (fun j => hρ _ _) (fun j p => hρl j (s j) p)
    set T := ∑ j, ρ j (s j) with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => hρ _ _
    have h3 : ∏ j, C * Real.exp (-r * ρ j (s j)) = C^c.length * Real.exp (-r * T) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.mul_sum]
    have h4 : ∏ j : Fin c.length, C * Real.exp (-(r/2) * ρ j (s j)) =
        C^c.length * Real.exp (-(r/2) * T) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.mul_sum]
    have h5 : Real.exp (-vh * diameter (ℓ ∘ s)) * Real.exp (-r * T) ≤
        Real.exp (-κ * diameter lab) * Real.exp (-(r/2) * T) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have m1 := mul_le_mul_of_nonneg_left h2 hκ0
      have m2 : κ * (diameter (ℓ ∘ s) : ℝ) ≤ vh * diameter (ℓ ∘ s) :=
        mul_le_mul_of_nonneg_right hκv (Nat.cast_nonneg _)
      have m3 : (2 * κ) * T ≤ (r/2) * T := mul_le_mul_of_nonneg_right (by linarith) hT0
      nlinarith
    have h6 : ∏ j : Fin c.length, C * Real.exp (-(r/2) * ρ j (s j)) ≤
        ∏ j, C * Real.exp (-(r/2) * siteDist (ℓ (s j)) (lab (c.emb j
          ⟨0, c.partSize_pos j⟩))) := by
      refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hC (Real.exp_nonneg _)) fun j _ => ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      exact mul_le_mul_of_nonpos_left (hρl j (s j) _) (neg_nonpos.mpr hr2)
    calc (A * Real.exp (-vh * diameter (ℓ ∘ s))) * ∏ j, ‖w j (s j)‖
        ≤ (A * Real.exp (-vh * diameter (ℓ ∘ s))) * (C^c.length * Real.exp (-r * T)) :=
          mul_le_mul_of_nonneg_left (h1.trans_eq h3) (mul_nonneg hA (Real.exp_nonneg _))
      _ = A * C^c.length *
          (Real.exp (-vh * diameter (ℓ ∘ s)) * Real.exp (-r * T)) := by ring
      _ ≤ A * C^c.length * (Real.exp (-κ * diameter lab) * Real.exp (-(r/2) * T)) :=
          mul_le_mul_of_nonneg_left h5 (mul_nonneg hA (pow_nonneg hC _))
      _ = A * Real.exp (-κ * diameter lab) *
          ∏ j : Fin c.length, C * Real.exp (-(r/2) * ρ j (s j)) := by
          rw [h4]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (mul_nonneg hA (Real.exp_nonneg _))
  refine (Finset.sum_le_sum fun s _ => hterm s).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA (Real.exp_nonneg _))
  rw [← Fintype.prod_sum (fun j i => C * Real.exp (-(r/2) * siteDist (ℓ i) (lab (c.emb j
    ⟨0, c.partSize_pos j⟩))))]
  refine (Finset.prod_le_prod₀ (g := fun _ => C * S) (fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg hC (Real.exp_nonneg _)) fun j _ => ?_).trans_eq ?_
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hS _) hC
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The number of ordered partitions entering the derivatives of order at most eight. -/
@[expose] noncomputable def partitionCount : ℝ :=
  ∑ a ∈ Finset.range 9, (Fintype.card (OrderedFinpartition a) : ℝ)

theorem partitionCount_nonneg : 0 ≤ partitionCount :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Composition of a function with decaying joint derivatives and local variables. -/
theorem chain_blocks {R : ℕ} [NeZero R] {ι E F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : JetData E (Site R R)) (hδ : ∀ x y, Q.δ x y = siteDist x y) (hτ : Q.τ = 1)
    (ℓ : ι → Site R R) (φ : ι → E → F) {C : ℝ}
    (hφ : ∀ i, Q.Bd (ℓ i) 8 (φ i) 0 C 0) (L : (ι → F) → ℝ)
    (hL : ContDiffAt ℝ (⊤ : ℕ∞) L (fun i => φ i Q.p)) {A vh κ S : ℝ} (hA : 0 ≤ A)
    (hκ0 : 0 ≤ κ) (hκv : κ ≤ vh) (hκr : 4 * κ ≤ Q.r)
    (hS : ∀ y, ∑ i, Real.exp (-(Q.r/2) * siteDist (ℓ i) y) ≤ S) (hS0 : 0 ≤ S)
    (hjet : ∀ (k : ℕ), 1 ≤ k → k ≤ 8 → ∀ (s : Fin k → ι) (u : Fin k → F), (∀ j, ‖u j‖ ≤ 1) →
      ‖iteratedFDeriv ℝ k L (fun i => φ i Q.p) (fun j => Pi.single (s j) (u j))‖ ≤
        A * Real.exp (-vh * diameter (ℓ ∘ s)))
    {a : ℕ} (ha : 1 ≤ a) (ha8 : a ≤ 8) (J : Fin a → Fin Q.m) :
    ‖Q.jet (fun p => L fun i => φ i p) J‖ ≤
      partitionCount * A * max 1 (C * S)^8 * Real.exp (-κ * diameter (Q.lab ∘ J)) := by
  set Φ : E → ι → F := fun p i => φ i p with hΦ
  have hφs : ∀ i, ContDiffAt ℝ a (φ i) Q.p := fun i =>
    (((hφ i).smooth.contDiffAt (Q.isOpen.mem_nhds Q.mem))).of_le
      (by exact_mod_cast le_top (a := (a : ℕ∞)))
  have hΦs : ContDiffAt ℝ a Φ Q.p := contDiffAt_pi.mpr hφs
  have hLa : ContDiffAt ℝ a L (Φ Q.p) := hL.of_le (by exact_mod_cast le_top (a := (a : ℕ∞)))
  have hcomp := iteratedFDeriv_comp hLa hΦs (le_refl (a : WithTop ℕ∞))
  have he : Q.jet (fun p => L fun i => φ i p) J =
      ∑ c : OrderedFinpartition a, iteratedFDeriv ℝ c.length L (Φ Q.p)
        (fun b => Q.jet Φ (J ∘ c.emb b)) := by
    unfold JetData.jet
    change iteratedFDeriv ℝ a (L ∘ Φ) Q.p _ = _
    rw [hcomp]
    simp only [FormalMultilinearSeries.taylorComp, sum_apply,
      FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
      OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries]
    rfl
  have happly : ∀ (c : OrderedFinpartition a) (j : Fin c.length) (i : ι),
      Q.jet Φ (J ∘ c.emb j) i = Q.jet (φ i) (J ∘ c.emb j) := by
    intro c j i
    have hpi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) i).iteratedFDeriv_comp_left
      hΦs (i := c.partSize j) (by exact_mod_cast c.partSize_le j)
    unfold JetData.jet
    change _ = iteratedFDeriv ℝ (c.partSize j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) i ∘ Φ) Q.p _
    rw [hpi]
    rfl
  have hC : 0 ≤ max 0 C := le_max_left _ _
  have hterm : ∀ c : OrderedFinpartition a,
      ‖iteratedFDeriv ℝ c.length L (Φ Q.p) (fun b => Q.jet Φ (J ∘ c.emb b))‖ ≤
        A * max 1 (C * S)^8 * Real.exp (-κ * diameter (Q.lab ∘ J)) := by
    intro c
    have hlen : 1 ≤ c.length := c.length_pos (by omega)
    have hlen8 : c.length ≤ 8 := c.length_le.trans ha8
    have hb := partition_bound (a := a) ℓ (Q.lab ∘ J) c
      (iteratedFDeriv ℝ c.length L (Φ Q.p)) (fun b => Q.jet Φ (J ∘ c.emb b))
      (A := A) (vh := vh) (r := Q.r) (κ := κ) (S := S) (C := max 0 C) hA Q.r_nonneg hκ0 hκv
      hκr hC hS (hjet _ hlen hlen8)
      (fun j i => max 0 (Q.reach (ℓ i) (J ∘ c.emb j))) (fun _ _ => le_max_left _ _)
      (fun j i p => by
        refine le_trans ?_ (le_max_right _ _)
        rw [← hδ]
        exact JetData.le_reach (J ∘ c.emb j) p)
      (fun j i => by
        rw [happly]
        have h := (hφ i).bound (c.partSize j) ((c.partSize_le j).trans ha8) (J ∘ c.emb j)
        unfold JetData.env at h
        rw [hτ, one_zpow, mul_one] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
    refine hb.trans ?_
    have hpow : (max 0 C * S)^c.length ≤ max 1 (C * S)^8 := by
      have h1 : max 0 C * S ≤ max 1 (C * S) := by
        rw [max_mul_of_nonneg _ _ hS0, zero_mul]
        exact max_le (zero_le_one.trans (le_max_left _ _)) (le_max_right _ _)
      exact (pow_le_pow_left₀ (mul_nonneg hC hS0) h1 _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hlen8)
    refine (mul_le_mul_of_nonneg_left hpow (mul_nonneg hA (Real.exp_nonneg _))).trans_eq ?_
    ring
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (OrderedFinpartition a) : ℝ) ≤ partitionCount :=
    Finset.single_le_sum (f := fun a => (Fintype.card (OrderedFinpartition a) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
  refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg hA (pow_nonneg
    (zero_le_one.trans (le_max_left _ _)) _)) (Real.exp_nonneg _))).trans_eq ?_
  ring

end SigmaModel.ConditionalWallDerivatives
