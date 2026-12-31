module

public import SigmaModel.Defs.Spin.Action
public import SigmaModel.Proofs.Spin.Smoothing.Charts
public import SigmaModel.Proofs.Spin.Smoothing.Cutoff
public import SigmaModel.Proofs.Obs.Jets.RotationCoordinates

/-!
# Jets of the clipped bulk action for SpinActionSmoothing

The finite patch inherits the scale-u mixed rotation jets of the plane functions
(L3267–L3269). Only terms with their bonds inside the patch enter the sum.
-/

public section

namespace SigmaModel.SpinSmoothing

open Bg LocDerivative

open Classical in
@[expose] noncomputable def extend_patch {n : ℕ} {S : Finset Lattice} (e : Sph n) (q : Config S n) :
    Config Lattice n := fun x => if hx : x ∈ S then q ⟨x, hx⟩ else e

open Classical in
private noncomputable def extend_skew {n m : ℕ} {S : Finset Lattice} (A : Fin m → S → Skew n) :
    Fin m → Lattice → Skew n := fun j x => if hx : x ∈ S then A j ⟨x, hx⟩ else 0

private theorem rotate_extend {n m : ℕ} {S : Finset Lattice}
    (e : Sph n) (A : Fin m → S → Skew n) (t : Fin m → ℝ) (q : Config S n) :
    rotateSpins (extend_skew A) t (extend_patch e q) = extend_patch e (rotateSpins A t q) := by
  classical
  funext x
  by_cases hx : x ∈ S
  · simp only [extend_patch, dite_eq_left hx, rotateSpins, extend_skew]
  · simp only [rotateSpins, extend_skew, dite_eq_right hx, smul_zero, Finset.sum_const_zero,
      extend_patch]
    apply Subtype.ext
    rw [ObsJets.skewRot_ambient]
    simp

private theorem jet_budget_restriction {n r M : ℕ} {S P : Finset Lattice}
    {X : Finset (EdgeOf Lattice)} {u N δ : ℝ} {F : TermFamily ℝ n Lattice}
    (hF : F.IsRegular Periods.plane r M u 64 δ)
    (hN : Periods.plane.JetLe r u 0 X (F 0 P X) N)
    (e : Sph n) (q : Config S n) (hu : 0 < u)
    (hq : ∀ i ∈ X, ‖Periods.plane.diff (extend_patch e q) i‖ < 4 * u) :
    (∀ (m : ℕ) (A : Fin m → S → Skew n),
      ContDiffAt ℝ r (fun t => F 0 P X (extend_patch e (rotateSpins A t q))) 0) ∧
    (∀ m ≤ r, ∀ A : Fin m → S → Skew n,
      (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) →
        |iteratedFDeriv ℝ m (fun t => F 0 P X (extend_patch e (rotateSpins A t q))) 0
          (fun j => Pi.single j 1)| ≤ N) := by
  classical
  refine ⟨fun m A => ?_, ?_⟩
  · simpa only [rotate_extend] using
      hF.smooth 0 P X (extend_patch e q) hq m (extend_skew A)
  · obtain ⟨a, ha, hab⟩ := hN
    have ha₀ (j : ℕ) (hj : j ∈ Finset.range (r + 1)) : 0 ≤ a j :=
      (norm_nonneg _).trans (hab j (by simpa using hj) _ hq (fun _ _ => 0) (by
        intro k x v
        simp only [Submodule.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
        positivity))
    intro m hm A hA
    have hA' (j : Fin m) (x : Lattice) (v : Amb n) :
        ‖Matrix.toEuclideanLin (extend_skew A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          u * (1 + (Periods.plane.graphDist x 0 : ℝ)) ^ 8 * ‖v‖ := by
      by_cases hx : x ∈ S
      · simp only [extend_skew, dite_eq_left hx]
        refine (hA j ⟨x, hx⟩ v).trans ?_
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hu.le (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))
          (norm_nonneg _)
      · simp only [extend_skew, dite_eq_right hx, Submodule.coe_zero, map_zero,
          LinearMap.zero_apply, norm_zero]
        positivity
    rw [← Real.norm_eq_abs]
    simpa only [rotate_extend] using (hab m hm _ hq (extend_skew A) hA').trans
      ((Finset.single_le_sum ha₀ (Finset.mem_range.mpr (by omega))).trans ha)

private theorem chord_eq_extended {n : ℕ} {S : Finset Lattice} (e : Sph n)
    (q : Config S n) (i : EdgeOf Lattice) (hb : i.1 ∈ S) (ht : Periods.plane.tip i ∈ S) :
    Periods.plane.diff (extend_patch e q) i =
      (q ⟨Periods.plane.tip i, ht⟩ : Amb n) - q ⟨i.1, hb⟩ := by
  simp only [Periods.diff, extend_patch, dite_eq_left ht, dite_eq_left hb]

private theorem budget_nonnegative {n r : ℕ} {f : Config Lattice n → ℝ} {o : Lattice}
    {X : Finset (EdgeOf Lattice)} {u N : ℝ} (e : Sph n)
    (hu : 0 < u) (hN : Periods.plane.JetLe r u o X f N) : 0 ≤ N := by
  obtain ⟨a, ha, hb⟩ := hN
  apply le_trans _ ha
  refine Finset.sum_nonneg fun m hm => ?_
  have hshort : ∀ i ∈ X, ‖Periods.plane.diff (fun _ => e) i‖ < 4 * u := by
    intro i hi
    simpa only [Periods.diff, sub_self, norm_zero] using (show 0 < 4 * u by positivity)
  have h := hb m (by simpa using hm) (fun _ => e) hshort (fun _ _ => 0) (by
    intro j x v
    simp only [Submodule.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
    positivity)
  exact (norm_nonneg _).trans h

private theorem patch_term_jet (n : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 1 ≤ D ∧
      ∀ {S P : Finset Lattice} {X : Finset (EdgeOf Lattice)} {M : ℕ} {u N δ : ℝ}
        {F : TermFamily ℝ n Lattice}, 0 < u → u ≤ 1 →
        F.IsRegular Periods.plane 8 M u 64 δ →
        Periods.plane.JetLe 8 u 0 X (F 0 P X) N →
        Periods.plane.sites X ⊆ S →
        ∀ (e : Sph n) (q : Config S n),
          ∃ f : (S → Amb n) → ℝ,
            (∀ p, f (ambientConfig p) =
              F 0 P X (extend_patch e p) * spinActionMask u X (extend_patch e p)) ∧
            ContDiffAt ℝ 6 f (ambientConfig q) ∧
            JetBound 6 f (ambientConfig q) (C * N) ((1 + 2 * D * X.card) / u) := by
  classical
  obtain ⟨C, hC, hext⟩ := scaled_patch_jet 6
  obtain ⟨D, hD, hclip⟩ := clipped_patch_jet n 6
  refine ⟨C, D, hC, hD, ?_⟩
  intro S P X M u N δ F hu hu₁ hF hN hX e q
  let base (i : X) : S := ⟨i.1.1, hX (by
    simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
    exact Or.inl ⟨i.1, i.2, rfl⟩)⟩
  let tip (i : X) : S := ⟨Periods.plane.tip i.1, hX (by
    simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨i.1, i.2, rfl⟩)⟩
  let G (p : Config S n) := F 0 P X (extend_patch e p)
  have hN₀ := budget_nonnegative e hu hN
  have hfLocal (hq : ∀ i ∈ (Finset.univ : Finset X),
      ‖(q (tip i) : Amb n) - (q (base i) : Amb n)‖ < 4 * u) :
      ∃ f : (S → Amb n) → ℝ, (∀ p, f (ambientConfig p) = G p) ∧
        ContDiffAt ℝ 6 f (ambientConfig q) ∧ JetBound 6 f (ambientConfig q) (C * N) u⁻¹ := by
    have hshort (i : EdgeOf Lattice) (hi : i ∈ X) :
        ‖Periods.plane.diff (extend_patch e q) i‖ < 4 * u := by
      let z : X := ⟨i, hi⟩
      have hz := hq z (Finset.mem_univ _)
      exact (congrArg norm (chord_eq_extended e q i (base z).2 (tip z).2)).symm ▸ hz
    obtain ⟨hs, hb⟩ := jet_budget_restriction hF hN e q hu hshort
    exact hext u N q G hu hu₁ (fun m A => (hs m A).of_le (by decide))
      (fun m hm => hb m (by omega))

  obtain ⟨f, hf, hfc, hfj⟩ := hclip (Finset.univ : Finset X) tip base u (C * N) G q hu
    (by positivity) hfLocal
  refine ⟨f, fun p => ?_, hfc, ?_⟩
  · rw [hf]
    unfold spinActionMask
    congr 1
    calc
      _ = ∏ i : X, descendingCutoff 1 2 (‖Periods.plane.diff (extend_patch e p) i.1‖ / u - 1) :=
        Finset.prod_congr rfl fun i _ => by
          rw [chord_eq_extended e p i (base i).2 (tip i).2, chordCutoff,
            norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), ← div_eq_inv_mul]
      _ = _ := by
        simpa only [Finset.attach_eq_univ] using Finset.prod_attach X
          (fun i => descendingCutoff 1 2 (‖Periods.plane.diff (extend_patch e p) i‖ / u - 1))
  · simpa only [Finset.card_univ, Fintype.card_coe] using hfj

/-- A uniform scaled ambient jet for the clipped action about one anchor. -/
theorem local_rough_jet (n : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 1 ≤ D ∧
      ∀ {Y : BulkPart ℝ n} {M : ℕ} {u δ σ : ℝ},
        0 < u → u ≤ 1 → 0 ≤ δ → Y.smooth.IsRegular Periods.plane 8 M u 64 δ →
        let S := spinActionPatch σ 0
        ∀ (e : Sph n) (q : Config S n),
          ∃ f : (S → Amb n) → ℝ,
            (∀ p, f (ambientConfig p) = spinActionRough Y M u σ 0 (extend_patch e p)) ∧
            ContDiffAt ℝ 6 f (ambientConfig q) ∧
            JetBound 6 f (ambientConfig q) (C * δ) ((1 + 4 * D * S.card) / u) := by
  classical
  obtain ⟨C, D, hC, hD, hterm⟩ := patch_term_jet n
  refine ⟨C, D, hC, hD, ?_⟩
  intro Y M u δ σ hu hu₁ hδ hY S e q
  let : Nonempty (Sph n) := ⟨e⟩
  let E := S ×ˢ (Finset.univ : Finset (Fin 2))
  let good (p : Finset Lattice × Finset (EdgeOf Lattice)) :=
    Periods.plane.sites p.2 ⊆ p.1 ∧ (Periods.plane.load M p.1 : ℝ) ≤ σ ^ 3
  let G := (S.powerset ×ˢ E.powerset).filter good
  obtain ⟨N, hN, hsum⟩ := hY.bound
  have hfit (p : G) : Periods.plane.sites p.1.2 ⊆ S := by
    have hp := Finset.mem_filter.mp p.2
    exact hp.2.1.trans (Finset.mem_powerset.mp (Finset.mem_product.mp hp.1).1)
  have hcard (p : G) : p.1.2.card ≤ 2 * S.card := by
    have hp := Finset.mem_filter.mp p.2
    refine (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_product.mp hp.1).2)).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hpos (p : Finset Lattice × Finset (EdgeOf Lattice)) : 0 ≤ N 0 p.1 p.2 :=
    budget_nonnegative e hu (hN 0 p.1 p.2)
  choose f hf hfc hfj using fun p : G => hterm hu hu₁ hY (hN 0 p.1.1 p.1.2) (hfit p) e q
  let g (v : S → Amb n) := ∑ j : G, f j v
  have hg : ContDiffAt ℝ 6 g (ambientConfig q) := ContDiffAt.sum fun j _ => hfc j
  have hNsum : (∑ p ∈ G, N 0 p.1 p.2) ≤ δ := by
    refine (Finset.sum_le_sum fun p _ => ?_).trans (hsum 0 G)
    exact le_mul_of_one_le_left (hpos p) (Real.one_le_exp (by positivity))
  refine ⟨g, ?_, hg, ?_⟩
  · intro p
    unfold g spinActionRough
    simp only [hf]
    have he := Finset.sum_attach G (fun j =>
      Y.smooth 0 j.1 j.2 (extend_patch e p) * spinActionMask u j.2 (extend_patch e p))
    rw [Finset.attach_eq_univ] at he
    rw [he, Finset.sum_filter, Finset.sum_product]
  · intro j hj
    unfold g
    rw [iteratedFDeriv_fun_sum_apply (fun p _ => (hfc p).of_le (by exact_mod_cast hj))]
    refine (norm_sum_le _ _).trans ?_
    have hle (p : G) : (1 + 2 * D * p.1.2.card) / u ≤ (1 + 4 * D * S.card) / u := by
      apply div_le_div_of_nonneg_right _ hu.le
      have hcr : (p.1.2.card : ℝ) ≤ 2 * S.card := by exact_mod_cast hcard p
      nlinarith [mul_le_mul_of_nonneg_left hcr (zero_le_one.trans hD)]
    calc
      _ ≤ ∑ p : G, C * N 0 p.1.1 p.1.2 * ((1 + 4 * D * S.card) / u) ^ j := by
        refine Finset.sum_le_sum fun p _ => (hfj p j hj).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hle p) j)
          (mul_nonneg hC.le (hpos p.1))
      _ = C * (∑ p : G, N 0 p.1.1 p.1.2) * ((1 + 4 * D * S.card) / u) ^ j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := by
        have hbudget : (∑ p : G, N 0 p.1.1 p.1.2) ≤ δ := by
          have he := Finset.sum_attach G (fun p => N 0 p.1 p.2)
          rw [Finset.attach_eq_univ] at he
          rw [he]
          exact hNsum
        gcongr

end SigmaModel.SpinSmoothing
