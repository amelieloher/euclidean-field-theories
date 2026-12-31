module

public import SigmaModel.Statements.Step.Formal
import SigmaModel.Proofs.Obs.TorusStep.TorusStep
import SigmaModel.Proofs.Obs.Fold.NormalEquations
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Statements.Obs.Assembly

/-!
# Kernel bounds for FormalAverage (L1943, L1962, L6825–L6843)
The fixed-grid exponential bounds needed for the displacement sums.
-/

public section

open scoped Matrix

namespace SigmaModel.StepSymmetry

theorem plane_coarse (g : StepGrid) : Periods.plane.IsCoarse g Periods.plane := by
  intro x
  constructor
  · intro h
    exact ⟨0, rfl, by simpa [Periods.plane] using h⟩
  · rintro ⟨Y, hY, rfl⟩
    have : Y = 0 := hY
    simp [this, Periods.plane]

private theorem plane_dist (x y : Lattice) :
    Periods.plane.dist x y = euclNorm (y - x) := by
  have h (z : {z : Lattice // Periods.plane.proj z = y - x}) : z.val = y - x := z.property
  have : Nonempty {z : Lattice // Periods.plane.proj z = y - x} := ⟨⟨_, rfl⟩⟩
  rw [Periods.dist, show (fun z : {z : Lattice // Periods.plane.proj z = y - x} =>
    euclNorm z.val) = fun _ => euclNorm (y - x) from funext fun z => congrArg _ (h z),
    ciInf_const]

private theorem base_apply (g : StepGrid) (Y : Lattice) :
    Periods.plane.blockBase g Periods.plane Y = g.mat *ᵥ Y := by
  simp [Periods.blockBase, Periods.siteOf, Periods.plane]

private theorem base_dist {g : StepGrid} (hg : g.IsLawful) (Y Z : Lattice) :
    Periods.plane.dist (Periods.plane.blockBase g Periods.plane Y)
      (Periods.plane.blockBase g Periods.plane Z) = g.side * Periods.plane.dist Y Z := by
  rw [plane_dist, base_apply, base_apply, ← Matrix.mulVec_sub, hg.euclNorm_mat,
    plane_dist]

private theorem kernel_relax {X Y : Type} {K : X → Y → ℝ} {d e : X → Y → ℝ}
    {a b r c : ℝ} (h : KernelLe d a K r c)
    (hle : ∀ x y, K x y ≠ 0 → b * e x y ≤ a * d x y) :
    KernelLe e b K r c := by
  have hpoint (x : X) (y : Y) :
      Real.exp (b * e x y) * ‖K x y‖ ≤ Real.exp (a * d x y) * ‖K x y‖ := by
    by_cases hz : K x y = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hle x y hz)) (norm_nonneg _)
  constructor
  · intro x
    have hs := (h.1 x).1.of_nonneg_of_le (fun y => by positivity) (hpoint x)
    exact ⟨hs, (hs.tsum_le_tsum (hpoint x) (h.1 x).1).trans (h.1 x).2⟩
  · intro y
    have hs := (h.2 y).1.of_nonneg_of_le (fun x => by positivity) (hpoint · y)
    exact ⟨hs, (hs.tsum_le_tsum (hpoint · y) (h.2 y).1).trans (h.2 y).2⟩

private theorem avg_weighted {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (a : ℝ) (ha : 0 ≤ a) :
    ∃ b : ℝ, 0 ≤ b ∧ KernelLe
      (fun Y x => Periods.plane.dist (Periods.plane.blockBase g Periods.plane Y) x)
      a g.avg b b := by
  classical
  obtain ⟨r, c, hr, hc, hb⟩ := ObsFold.avg_abs hg
  let M := ∑ k ∈ g.block, euclNorm k
  let b := Real.exp (a * M) * (r + c)
  have hM (Y x : Lattice) (h : g.avg Y x ≠ 0) :
      Periods.plane.dist (Periods.plane.blockBase g Periods.plane Y) x ≤ M := by
    rw [plane_dist, base_apply]
    have hm : x - g.mat *ᵥ Y ∈ g.block := by
      by_contra hn
      have hi : g.index (x - g.mat *ᵥ Y) ≠ 0 :=
        fun he => hn ((ObsFold.mem_block hg.lawful _).mpr he)
      exact h (by simp [StepGrid.avg, StepGrid.weight, StepGrid.rawWeight, hi])
    exact Finset.single_le_sum (fun k _ => show 0 ≤ euclNorm k from Real.sqrt_nonneg _) hm
  have hpt (Y x : Lattice) :
      Real.exp (a * Periods.plane.dist (Periods.plane.blockBase g Periods.plane Y) x) *
        ‖g.avg Y x‖ ≤ Real.exp (a * M) * ‖g.avg Y x‖ := by
    by_cases h : g.avg Y x = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM Y x h) ha)) (norm_nonneg _)
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at hb
  refine ⟨b, by dsimp [b]; positivity, ?_, ?_⟩
  · intro Y
    have h := (hb.1 Y).1.mul_left (Real.exp (a * M))
    have hs := h.of_nonneg_of_le (fun x => by positivity) (hpt Y)
    refine ⟨hs, (hs.tsum_le_tsum (hpt Y) h).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ((hb.1 Y).2.trans (le_add_of_nonneg_right hc))
      (Real.exp_pos _).le
  · intro x
    have h := (hb.2 x).1.mul_left (Real.exp (a * M))
    have hs := h.of_nonneg_of_le (fun Y => by positivity) (hpt · x)
    refine ⟨hs, (hs.tsum_le_tsum (hpt · x) h).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ((hb.2 x).2.trans (le_add_of_nonneg_left hr))
      (Real.exp_pos _).le

private theorem kernel_sum_rows {X Y Z : Type} {K : X ⊕ Y → Z → ℝ}
    {d : X ⊕ Y → Z → ℝ} {a r c s t : ℝ}
    (h₁ : KernelLe (fun x z => d (Sum.inl x) z) a (fun x z => K (Sum.inl x) z) r c)
    (h₂ : KernelLe (fun y z => d (Sum.inr y) z) a (fun y z => K (Sum.inr y) z) s t) :
    KernelLe d a K (max r s) (c + t) := by
  constructor
  · intro x
    cases x with
    | inl x => exact ⟨(h₁.1 x).1, (h₁.1 x).2.trans (le_max_left _ _)⟩
    | inr x => exact ⟨(h₂.1 x).1, (h₂.1 x).2.trans (le_max_right _ _)⟩
  · intro z
    let f (x : X ⊕ Y) := Real.exp (a * d x z) * ‖K x z‖
    change Summable f ∧ (∑' x, f x) ≤ c + t
    have ha : Summable (f ∘ Sum.inl) := (h₁.2 z).1
    have hb : Summable (f ∘ Sum.inr) := (h₂.2 z).1
    exact ⟨ha.sum f hb, (ha.tsum_sum hb).le.trans (add_le_add (h₁.2 z).2 (h₂.2 z).2)⟩

private theorem pred_weighted {g : StepGrid} (hg : g.IsLawful) {O : StepOps Lattice Lattice}
    {C : Lattice → Lattice → ℝ} {a K b : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hc : O.cov = C) (hp : O.pred = g.pred C)
    (hC : KernelLe Periods.plane.dist a O.cov K K)
    (hQ : KernelLe
      (fun Y x => Periods.plane.dist (Periods.plane.blockBase g Periods.plane Y) x)
      a g.avg b b) :
    KernelLe (fun x Y => Periods.plane.dist x (Periods.plane.blockBase g Periods.plane Y))
      a O.pred (K * b) (K * b) := by
  have hQt : KernelLe
      (fun x Y => Periods.plane.dist x (Periods.plane.blockBase g Periods.plane Y))
      a (kerT g.avg) b b := by
    constructor
    · intro x
      simpa only [kerT, ObsEnergy.dist_symm Periods.plane x] using hQ.2 x
    · intro Y
      simpa only [kerT, fun x => ObsEnergy.dist_symm Periods.plane
        x (Periods.plane.blockBase g Periods.plane Y)] using hQ.1 Y
  rw [hp, ObsFold.pred_eq hg, ← hc]
  exact (ObsEnergy.weighted_mul Periods.plane id id
    (Periods.plane.blockBase g Periods.plane) ha hK hK hb hb hC hQt).2

theorem regular_small {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted 𝒞 g sym κ C ε ε') :
    ∃ a b : ℝ, 0 < a ∧ O.SmallOn g Periods.plane Periods.plane a b := by
  obtain ⟨a, K, ha, hC⟩ := h.regular.cov.decay
  have hK : 0 ≤ K := (tsum_nonneg (fun _ => by positivity)).trans (hC.1 0).2
  have hg := h.regular.grid.lawful
  have hside : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hside' : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  let r := min a (𝒞.c / g.side)
  have hr : 0 < r := lt_min ha (div_pos h.valid.c_pos hside)
  have hra : r ≤ a := min_le_left _ _
  have hrc : r ≤ 𝒞.c :=
    (min_le_right _ _).trans (div_le_self h.valid.c_pos.le hside')
  have hrs : r * g.side ≤ 𝒞.c :=
    (le_div_iff₀ hside).mp (min_le_right _ _)
  obtain ⟨_, hC', hR, hR', hM, hM', hN⟩ := TorusStep.proof O g 𝒞.c₀ 𝒞.c 𝒞.B a K
    Lattice Lattice Periods.plane Periods.plane h.valid.c_pos ha hg h.regular.step.2.2.1
    h.regular.exact h.regular.bounded h.regular.covariant
    ⟨C, ε, ε', h.regular.step, hC,
      fun x y Z => ObsFold.cov_translate h.regular.grid h.regular.form h.regular.cov Z x y⟩
    (plane_coarse g)
  rw [StepOps.fold_plane] at hC' hR hR' hM hM' hN
  have hCr := kernelLe_mono (ObsEnergy.dist_nonneg Periods.plane) hra le_rfl le_rfl hC'
  obtain ⟨b, hb, hQ⟩ := avg_weighted h.regular.grid r hr.le
  have hP := pred_weighted hg hr.le hK hb h.regular.step.1 h.regular.step.2.1 hCr hQ
  have hQr := h.regular.step.2.2.1.symm ▸ hQ
  have hMf : KernelLe
      (fun (ρ : RowOf Lattice) (f : RowOf Lattice) =>
        Periods.plane.dist (rowSite ρ) (Periods.plane.blockBase g Periods.plane (rowSite f)))
      r (fun ρ f => O.isoM (Sum.inl ρ) f)
      (Real.exp 𝒞.c * (𝒞.B / g.side)) (Real.exp 𝒞.c * (𝒞.B * g.side)) :=
    kernel_relax hM (fun x y _ => by
      rw [← mul_div_assoc, le_div_iff₀ hside]
      simpa only [mul_right_comm r, Periods.blockBase, Periods.siteOf, add_zero] using
        mul_le_mul_of_nonneg_right hrs (ObsEnergy.dist_nonneg Periods.plane (rowSite x)
          (Periods.plane.blockBase g Periods.plane (rowSite y))))
  have hMc : KernelLe
      (fun Y (f : RowOf Lattice) => Periods.plane.dist
        (Periods.plane.blockBase g Periods.plane Y)
        (Periods.plane.blockBase g Periods.plane (rowSite f)))
      r (fun Y f => O.isoM (Sum.inr Y) f) 𝒞.B 𝒞.B :=
    kernel_relax hM' (fun Y f _ => by
      rw [base_dist hg, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hrs (ObsEnergy.dist_nonneg Periods.plane Y (rowSite f)))
  have hMsum := kernel_sum_rows (d := fun ρ (f : RowOf Lattice) =>
    Periods.plane.dist (Sum.elim rowSite (Periods.plane.blockBase g Periods.plane) ρ)
      (Periods.plane.blockBase g Periods.plane (rowSite f))) hMf hMc
  let B := K + b + K * b + 𝒞.B + Real.exp 𝒞.c * (𝒞.B / g.side) +
    Real.exp 𝒞.c * (𝒞.B * g.side)
  have hb₀ : 0 ≤ 𝒞.B := h.valid.B_pos.le
  have he₁ : 0 ≤ Real.exp 𝒞.c * (𝒞.B / g.side) := by positivity
  have he₂ : 0 ≤ Real.exp 𝒞.c * (𝒞.B * g.side) := by positivity
  have hKb : 0 ≤ K * b := mul_nonneg hK hb
  have h1 : K ≤ B := by dsimp [B]; linarith
  have h2 : b ≤ B := by dsimp [B]; linarith
  have h3 : K * b ≤ B := by dsimp [B]; linarith
  have h4 : 𝒞.B ≤ B := by dsimp [B]; linarith
  have h5 : max (Real.exp 𝒞.c * (𝒞.B / g.side)) 𝒞.B ≤ B := by
    apply max_le
    · dsimp [B]; linarith
    · exact h4
  have h6 : Real.exp 𝒞.c * (𝒞.B * g.side) + 𝒞.B ≤ B := by dsimp [B]; linarith
  exact ⟨r, B, hr, ⟨ObsEnergy.kernel_mono hCr h1 h1,
    ObsEnergy.kernel_mono hP h3 h3, ObsEnergy.kernel_mono hQr h2 h2,
    kernelLe_mono (fun _ _ => ObsEnergy.dist_nonneg _ _ _) hrc h4 h4 hR,
    kernelLe_mono (fun _ _ => ObsEnergy.dist_nonneg _ _ _) hrc h4 h4 hR',
    ObsEnergy.kernel_mono hMsum h5 h6,
    kernelLe_mono (fun _ _ => ObsEnergy.dist_nonneg _ _ _) hrc h4 h4 hN⟩⟩

end SigmaModel.StepSymmetry
