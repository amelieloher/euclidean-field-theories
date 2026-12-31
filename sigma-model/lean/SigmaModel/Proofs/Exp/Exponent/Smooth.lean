module

public import SigmaModel.Statements.Exp.Product
import SigmaModel.Proofs.Obs.Grid.Geometry

/-!
# SmoothExponentIdentity and ExponentIdentity (L1433–L1468, L1494–L1499)

The block labels partition the fine sites. On an active pattern the replacement
graph mask agrees with the original mask. The finite sum is then regrouped by
the blocks of its anchor and support.
-/

public section

open scoped Matrix

namespace SigmaModel
namespace ExpExponent

private theorem blockOf_proj {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {g : StepGrid} {T : Periods G} {T' : Periods G'} (hg : g.IsLawful)
    (hc : T.IsCoarse g T') (z : Lattice) :
    T.blockOf g T' (T.proj z) = T'.proj (g.index z) := by
  have hp : T.proj (T.lift (T.proj z) - z) = 0 := by
    rw [map_sub, T.proj_lift, sub_self]
  obtain ⟨Y, hY, he⟩ := (hc _).mp hp
  have hl : T.lift (T.proj z) = z + g.mat *ᵥ Y := by
    rw [← he]
    abel
  unfold Periods.blockOf
  rw [hl, hg.index_add, map_add, hY, add_zero]

private theorem mem_sitesOf {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {g : StepGrid} {T : Periods G} {T' : Periods G'} (hg : g.IsLawful)
    (hc : T.IsCoarse g T') (B : Finset G') (x : G) :
    x ∈ sitesOf g T T' B ↔ T.blockOf g T' x ∈ B := by
  classical
  unfold sitesOf
  constructor
  · intro hx
    obtain ⟨Y, hY, h⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    have hi := (ObsGrid.mem_block_iff_index hg k).mp hk
    rw [Periods.siteOf, blockOf_proj hg hc, add_comm (g.mat *ᵥ T'.lift Y) k,
      hg.index_add, hi, zero_add, T'.proj_lift]
    exact hY
  · intro hx
    let i := g.index (T.lift x)
    let Y := T'.proj i
    let k := T.lift x - g.mat *ᵥ i
    have hk : k ∈ g.block := by
      apply (ObsGrid.mem_block_iff_index hg k).mpr
      have hi := hg.index_add k i
      have he : k + g.mat *ᵥ i = T.lift x := sub_add_cancel _ _
      rw [he] at hi
      exact add_right_cancel (hi.symm.trans (zero_add _).symm)
    have hY : T'.proj (T'.lift Y - i) = 0 := by
      rw [map_sub, T'.proj_lift]
      exact sub_self _
    have hp := (hc _).mpr ⟨_, hY, rfl⟩
    rw [Matrix.mulVec_sub] at hp
    refine Finset.mem_biUnion.mpr ⟨Y, hx, Finset.mem_image.mpr ⟨k, hk, ?_⟩⟩
    unfold Periods.siteOf
    rw [show g.mat *ᵥ T'.lift Y + k =
      T.lift x + (g.mat *ᵥ T'.lift Y - g.mat *ᵥ i) by dsimp [k]; abel,
      map_add, T.proj_lift, hp, add_zero]

section Mask

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem marked_near (e : EdgeOf G) (hm : Sum.inl e ∈ s.m) :
    X.Near s.m 14 (X.T.bondPlace e) := by
  refine ⟨Sum.inl e, hm, ?_⟩
  change X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace e) ≤ _
  have hb : BddBelow (Set.range (fun z : {z : Lattice // X.T.proj z = 0} =>
      euclNorm (X.T.bondPlace e - X.T.bondPlace e + 2 • (z : Lattice)) / 2)) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)⟩
  have h := ciInf_le hb (⟨0, map_zero X.T.proj⟩ : {z : Lattice // X.T.proj z = 0})
  have h0 : X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace e) ≤ 0 := by
    simpa [Periods.placeDist, euclNorm] using h
  exact h0.trans (by positivity)

private theorem cutoff_ne_zero {a b z : ℝ} (hab : a < b)
    (h : Bg.descendingCutoff a b z ≠ 0) : z < b := by
  by_contra! hz
  have h1 : 1 ≤ (z - a) / (b - a) := by
    apply (le_div_iff₀ (sub_pos.mpr hab)).2
    linarith
  exact h (by simp [Bg.descendingCutoff, Real.smoothTransition.one_of_one_le h1])

private theorem cutoff_eq_one {a b z : ℝ} (hab : a < b) (hz : z ≤ a) :
    Bg.descendingCutoff a b z = 1 := by
  have h0 : (z - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_nonneg.mpr hab.le)
  simp [Bg.descendingCutoff, Real.smoothTransition.zero_of_nonpos h0]

private theorem unmarked_short (hu : 0 < X.u)
    {act : Finset (EdgeOf G)} {A : G' → Option Lattice}
    (ht : X.allTests s act A ≠ 0) {e : EdgeOf G} (he : e ∈ X.edges s.B)
    (hm : Sum.inl e ∉ s.m) : ‖X.T.diff s.q e‖ ≤ X.u / 2 := by
  classical
  unfold StepOn.allTests at ht
  have h := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1 e he
  simp only [hm, ↓reduceIte] at h
  change Bg.descendingCutoff ((X.u / 4) ^ 2) ((X.u / 2) ^ 2)
    (‖X.T.diff s.q e‖ ^ 2) ≠ 0 at h
  have hab : (X.u / 4) ^ 2 < (X.u / 2) ^ 2 := by nlinarith
  have hs := cutoff_ne_zero hab h
  nlinarith [norm_nonneg (X.T.diff s.q e)]

private theorem graphMask_eq (hu : 0 < X.u) (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') [Fintype G'] {act : Finset (EdgeOf G)}
    {A : G' → Option Lattice} (ha : X.IsActive s act A) (E : Finset (EdgeOf G)) :
    X.graphMask s E = (by classical exact if X.T.Short X.u E s.q then 1 else 0) := by
  classical
  by_cases hfar : ∀ e ∈ E, ¬ X.Near s.m 14 (X.T.bondPlace e)
  · have hshort : ∀ e ∈ E, ‖X.T.diff s.q e‖ ≤ X.u / 2 := by
      intro e he
      have hem : e ∈ X.edges s.B := by
        rw [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨?_, Finset.mem_univ _⟩, ?_⟩ <;>
          rw [StepOn.sites, mem_sitesOf hg hc, ha.region] <;> exact Finset.mem_univ _
      exact unmarked_short X s hu ha.tests hem
        (fun hm => hfar e he (marked_near X s e hm))
    have hs : X.T.Short X.u E s.q := fun e he => (hshort e he).trans (by linarith)
    have hp : (∏ e ∈ E, Bg.descendingCutoff ((X.u / 2) ^ 2) (X.u ^ 2)
        (‖X.T.diff s.q e‖ ^ 2)) = 1 := by
      apply Finset.prod_eq_one
      intro e he
      refine cutoff_eq_one (by nlinarith) ?_
      nlinarith [hshort e he, norm_nonneg (X.T.diff s.q e)]
    simp only [StepOn.graphMask, hs, hp, ↓reduceIte, ite_self]
  · simp only [StepOn.graphMask, hfar, ↓reduceIte]

end Mask

section Regroup

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
  (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')

include hg hc

private theorem support_in_blocks (Q : Finset G) (P : Finset G')
    (hP : blocksOf X.g X.T X.T' Q = P) : Q ⊆ X.sites P := by
  classical
  intro x hx
  rw [StepOn.sites, mem_sitesOf hg hc, ← hP, blocksOf]
  exact Finset.mem_image_of_mem _ hx

private theorem graph_in_blocks (Q : Finset G) (P : Finset G') (E : Finset (EdgeOf G))
    (hP : blocksOf X.g X.T X.T' Q = P) (hE : X.T.sites E ⊆ Q) :
    E ⊆ X.edges P := by
  classical
  have hs := hE.trans (support_in_blocks X hg hc Q P hP)
  intro e he
  rw [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨hs ?_, Finset.mem_univ _⟩, hs ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)

variable [Fintype G]

open Classical in
private theorem smoothExp_fiber {r : ℕ} {δ : ℝ}
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ) (o : G') (P : Finset G') :
    X.smoothExp s o P =
      -(∑ x ∈ Finset.univ.filter (fun x => X.T.blockOf X.g X.T' x = o),
        ∑ Q ∈ Finset.univ.filter (fun Q => blocksOf X.g X.T X.T' Q = P),
          ∑ E, (X.graphMask s E : 𝕜) * X.F x Q E s.q) := by
  classical
  unfold StepOn.smoothExp
  congr 1
  apply Finset.sum_congr
  · ext x
    simp [StepOn.sites, mem_sitesOf hg hc]
  · intro x _
    have hQ : ((X.sites P).powerset.filter fun Q => blocksOf X.g X.T X.T' Q = P) =
        Finset.univ.filter (fun Q => blocksOf X.g X.T X.T' Q = P) := by
      ext Q
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨support_in_blocks X hg hc Q P h, h⟩⟩
    rw [hQ]
    apply Finset.sum_congr rfl
    intro Q hQmem
    have hP := (Finset.mem_filter.mp hQmem).2
    apply Finset.sum_subset (Finset.subset_univ _)
    intro E _ hE
    have hz : X.F x Q E = 0 := by
      by_contra! hne
      exact hE (Finset.mem_powerset.mpr
        (graph_in_blocks X hg hc Q P E hP (hF.supp x Q E hne).2.1))
    simp [hz]

end Regroup

open Classical in
private theorem sum_by_two_fibers {I K M : Type} [Fintype I] [Fintype K]
    [AddCommMonoid M] (a : I → K) (b : Finset I → Finset K) (f : I → Finset I → M) :
    (∑ k, ∑ l, ∑ i ∈ Finset.univ.filter (fun i => a i = k),
      ∑ j ∈ Finset.univ.filter (fun j => b j = l), f i j) = ∑ i, ∑ j, f i j := by
  classical
  calc
    _ = ∑ k, ∑ i ∈ Finset.univ.filter (fun i => a i = k),
          ∑ l, ∑ j ∈ Finset.univ.filter (fun j => b j = l), f i j := by
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_comm
    _ = ∑ k, ∑ i ∈ Finset.univ.filter (fun i => a i = k), ∑ j, f i j := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_fiberwise Finset.univ b (f i)
    _ = _ := Finset.sum_fiberwise Finset.univ a _

private theorem total_smooth_eq {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
    [Fintype G] [Fintype G'] (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') {r : ℕ} {δ : ℝ}
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ) :
    X.total s {.smooth} = -(∑ x, ∑ Q, ∑ E, (X.graphMask s E : 𝕜) * X.F x Q E s.q) := by
  classical
  rw [StepOn.total, Finset.sum_singleton]
  simp only [StepOn.expo, smoothExp_fiber X s hg hc hF, Finset.sum_neg_distrib]
  congr 1
  exact sum_by_two_fibers (X.T.blockOf X.g X.T') (blocksOf X.g X.T X.T')
    (fun x Q => ∑ E, (X.graphMask s E : 𝕜) * X.F x Q E s.q)

private theorem smooth_at {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
    [Fintype G] [Fintype G'] (hu : 0 < X.u) (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') {r : ℕ} {δ : ℝ}
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ) {act : Finset (EdgeOf G)}
    {A : G' → Option Lattice} (ha : X.IsActive s act A) :
    -(∑ x, ∑ Q, ∑ E, by
        classical exact if X.T.Short X.u E s.q then X.F x Q E s.q else 0) =
      X.total s {.smooth} := by
  classical
  rw [total_smooth_eq X s hg hc hF]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro Q _
  apply Finset.sum_congr rfl
  intro E _
  rw [graphMask_eq X s hu hg hc ha E]
  split_ifs <;> simp

end ExpExponent

theorem SmoothExponentIdentity.proof : SmoothExponentIdentity.Stmt := by
  intro n Cl hn _
  unfold ForDiskSteps Uniformly
  refine ⟨0, 1, 1, ?_⟩
  intro L hL σ a
  refine ⟨1, le_rfl, ?_⟩
  intro W _
  refine ⟨1, le_rfl, ?_⟩
  intro Kc _
  refine ⟨1, le_rfl, ?_⟩
  intro P _
  refine ⟨2, ?_⟩
  intro H hH k _ X₀ hX₀
  unfold Stepwise
  intro 𝕜 _ G G' _ _ X r δ κ hData hReg _ _ s act A ha
  have hX : X.toStepData.IsRegular Cl n L σ a W Kc P H k := by
    rw [hData]
    exact hX₀
  obtain ⟨ε, κ₀, C, _, hKernel, _⟩ := hX.kernels
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hγ : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL')) (by positivity)
  have hHk : 1 < stepH n L H k := by
    unfold stepH
    linarith [mul_nonneg hγ (Nat.cast_nonneg k)]
  have hu : 0 < X.u := by
    rw [hX.scaleU.1]
    exact div_pos (Real.rpow_pos_of_pos (Real.log_pos hHk) _) (Real.sqrt_pos.2 (by linarith))
  exact ExpExponent.smooth_at X s hu hKernel.grid.lawful hReg.coarse hReg.smooth ha

/-- Assemble the kinetic and smooth exponent identities (L1433–L1468, L1494–L1499). -/
theorem ExponentIdentity.proof_of (hK : KineticExponentIdentity.Stmt) : ExponentIdentity.Stmt :=
  exponentIdentity hK SmoothExponentIdentity.proof

end SigmaModel
