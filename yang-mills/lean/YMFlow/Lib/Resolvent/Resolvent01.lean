module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Statements.Gauss
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.OneStep.OneStep01

/-!
# YMFlow.Lib.Resolvent.Resolvent01

Library subject `Resolvent`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Byparts.Resample`
- `YMFlow.M1.Proofs.Cubes.Coord`
- `YMFlow.M1.Proofs.DerivNorm.Count`
- `YMFlow.M1.Proofs.Fluctuation.Tb`
- `YMFlow.M1.Proofs.Hinv.Equivar`
- `YMFlow.M1.Proofs.Hinv.Group`
- `YMFlow.M1.Proofs.Hinv.Perm`
- `YMFlow.M1.Proofs.Kcompare.Kernel`
- `YMFlow.M1.Proofs.TreeGauge.Cov`
- `YMFlow.M2.Proofs.BypartsP.Lp`
- `YMFlow.M2.Proofs.CritField.Lp.Family`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open MeasureTheory
open scoped ENNReal
open YMFlow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ]

/-- Resampling the coordinate `i` preserves the product of probability measures. -/
theorem measurePreserving_update (i : ι) :
    MeasurePreserving (fun p : (ι → X) × X => Function.update p.1 i p.2)
      ((Measure.pi fun _ : ι => μ).prod μ) (Measure.pi fun _ : ι => μ) := by
  have hm : Measurable (fun p : (ι → X) × X => Function.update p.1 i p.2) :=
    measurable_pi_lambda _ fun j => by
      by_cases hj : j = i
      · subst hj; simpa using measurable_snd
      · have : (fun p : (ι → X) × X => Function.update p.1 i p.2 j) = fun p => p.1 j :=
          funext fun p => Function.update_of_ne hj _ _
        rw [this]
        exact measurable_fst.eval
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (ι → X) × X => Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s i Set.univ) ×ˢ s i := by
    ext ⟨x, w⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · have := h j
        rwa [Function.update_of_ne hj] at this ⊢
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · have := h1 j
        rwa [Function.update_of_ne hj] at this ⊢
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => μ (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Bochner integrals: resample the coordinate `i` inside. -/
theorem integral_pi_update {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : ι)
    {g : (ι → X) → E} (hg : Integrable g (Measure.pi fun _ : ι => μ)) :
    ∫ x, g x ∂(Measure.pi fun _ : ι => μ) =
      ∫ x, (∫ w, g (Function.update x i w) ∂μ) ∂(Measure.pi fun _ : ι => μ) := by
  have h := measurePreserving_update (μ := μ) i
  have hg' : Integrable g (Measure.map (fun p : (ι → X) × X => Function.update p.1 i p.2)
      ((Measure.pi fun _ : ι => μ).prod μ)) := by rwa [h.map_eq]
  calc ∫ x, g x ∂(Measure.pi fun _ : ι => μ)
      = ∫ x, g x ∂(Measure.map (fun p : (ι → X) × X => Function.update p.1 i p.2)
          ((Measure.pi fun _ : ι => μ).prod μ)) := by rw [h.map_eq]
    _ = ∫ p, g (Function.update p.1 i p.2) ∂((Measure.pi fun _ : ι => μ).prod μ) :=
        integral_map h.measurable.aemeasurable hg'.aestronglyMeasurable
    _ = _ := integral_prod _ (hg'.comp_measurable h.measurable)

/-- Lower integrals: resample the coordinate `i` inside. -/
theorem lintegral_pi_update (i : ι) {g : (ι → X) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(Measure.pi fun _ : ι => μ) =
      ∫⁻ x, (∫⁻ w, g (Function.update x i w) ∂μ) ∂(Measure.pi fun _ : ι => μ) := by
  have h := measurePreserving_update (μ := μ) i
  calc ∫⁻ x, g x ∂(Measure.pi fun _ : ι => μ)
      = ∫⁻ x, g x ∂(Measure.map (fun p : (ι → X) × X => Function.update p.1 i p.2)
          ((Measure.pi fun _ : ι => μ).prod μ)) := by rw [h.map_eq]
    _ = ∫⁻ p, g (Function.update p.1 i p.2) ∂((Measure.pi fun _ : ι => μ).prod μ) :=
        lintegral_map hg h.measurable
    _ = _ := lintegral_prod _ (hg.comp h.measurable).aemeasurable

/-- The slice inequality integrates: a bound of each one-coordinate integral by a lower integral gives
the bound of the full integral. -/
theorem enorm_integral_pi_le (i : ι) {g : (ι → X) → ℝ} (hg : Integrable g (Measure.pi fun _ : ι => μ))
    {G : (ι → X) → ℝ≥0∞} (hG : Measurable G)
    (h : ∀ x, ‖∫ w, g (Function.update x i w) ∂μ‖ₑ ≤ ∫⁻ w, G (Function.update x i w) ∂μ) :
    ‖∫ x, g x ∂(Measure.pi fun _ : ι => μ)‖ₑ ≤ ∫⁻ x, G x ∂(Measure.pi fun _ : ι => μ) := by
  rw [integral_pi_update i hg, lintegral_pi_update i hG]
  exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono h)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open MeasureTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ} {b : ℕ} {L : ℕ+}

/-- The extension by one on the tree. -/
def treeExt (b : ℕ) (L : ℕ+) (x : FreeT b L → SU N) : Field (Torus L) (SU N) :=
  fun e => if h : inTreeT b e then 1 else x ⟨e, h⟩

theorem treeHaar_eq : treeHaar (N := N) b L = (Measure.pi fun _ : FreeT b L => haarSU N).map
    (treeExt b L) := rfl

theorem measurable_treeExt : Measurable (treeExt (N := N) b L) :=
  measurable_pi_lambda _ fun e => by
    by_cases h : inTreeT b e
    · simp only [treeExt, h, dite_true]; exact measurable_const
    · simp only [treeExt, h, dite_false]; exact measurable_pi_apply _

theorem treeExt_one (x : FreeT b L → SU N) (e : Link (Torus L)) (h : inTreeT b e) :
    treeExt b L x e = 1 := by simp [treeExt, h]

theorem treeExt_update (x : FreeT b L → SU N) (e' : FreeT b L) (W : SU N) :
    treeExt b L (Function.update x e' W) = Function.update (treeExt b L x) e'.1 W := by
  funext e
  by_cases h : inTreeT b e
  · have hne : e ≠ e'.1 := fun h' => e'.2 (h' ▸ h)
    simp [treeExt, h, Function.update_of_ne hne]
  · by_cases he : e = e'.1
    · subst he; simp [treeExt, h]
    · have hne : (⟨e, h⟩ : FreeT b L) ≠ e' := fun h' => he (congrArg Subtype.val h')
      simp [treeExt, h, Function.update_of_ne he, Function.update_of_ne hne]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open MeasureTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ} {b : ℕ} {L : ℕ+}
attribute [local instance] YMFlow.Lib.Haar.instProbHaarSU

/-- The slice inequality at every field which is one on the tree integrates against `treeHaar`. -/
theorem enorm_integral_treeHaar_le (e' : FreeT b L) {g : Field (Torus L) (SU N) → ℝ}
    (hg : Integrable g (treeHaar b L)) {G : Field (Torus L) (SU N) → ℝ≥0∞} (hG : Measurable G)
    (h : ∀ U : Field (Torus L) (SU N), (∀ e, inTreeT b e → U e = 1) →
      ‖∫ W, g (Function.update U e'.1 W) ∂haarSU N‖ₑ ≤
        ∫⁻ W, G (Function.update U e'.1 W) ∂haarSU N) :
    ‖∫ U, g U ∂treeHaar b L‖ₑ ≤ ∫⁻ U, G U ∂treeHaar b L := by
  rw [treeHaar_eq] at hg ⊢
  rw [integral_map measurable_treeExt.aemeasurable hg.aestronglyMeasurable,
    lintegral_map hG measurable_treeExt]
  refine enorm_integral_pi_le e' (hg.comp_measurable measurable_treeExt)
    (hG.comp measurable_treeExt) fun x => ?_
  simp only [Function.comp_apply, treeExt_update]
  exact h _ (treeExt_one x)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {L : ℕ+}

theorem mod_of_lt_two {a n : ℕ} (h : a < 2 * n) : a % n = if a < n then a else a - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem val_add_cast (y : Torus L) (a : ℕ) (ha : a < (L : ℕ)) :
    (y + (a : Torus L)).val = if y.val + a < (L : ℕ) then y.val + a else y.val + a - (L : ℕ) := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt ha]
  have := ZMod.val_lt y
  exact mod_of_lt_two (by omega)

theorem val_cast_sub (y : Torus L) (a : ℕ) (ha : a < (L : ℕ)) :
    ((a : Torus L) - y).val = if y.val ≤ a then a - y.val else a + (L : ℕ) - y.val := by
  have hy := ZMod.val_lt y
  have e : ((a : Torus L) - y) = ((a + (L : ℕ) - y.val : ℕ) : Torus L) := by
    have h1 : ((a + (L : ℕ) - y.val : ℕ) : Torus L) + y = (a : Torus L) := by
      have h2 : ((a + (L : ℕ) - y.val : ℕ) : Torus L) + ((y.val : ℕ) : Torus L) = a := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
      rwa [ZMod.natCast_zmod_val] at h2
    rw [← h1]; ring
  rw [e, ZMod.val_natCast]
  exact (mod_of_lt_two (by omega)).trans (by split_ifs <;> omega)

/-- The number of intervals is at most `L/R`: `M R ≤ L`. -/
theorem cubeCount_mul_le (R : ℕ) : cubeCount (L : ℕ) R * R ≤ (L : ℕ) := by
  unfold cubeCount
  have := Nat.div_mul_le_self (L : ℕ) (2 * R)
  calc 2 * ((L : ℕ) / (2 * R)) * R = (L : ℕ) / (2 * R) * (2 * R) := by ring
    _ ≤ (L : ℕ) := this

theorem succ_mul_le {L : ℕ+} {R : ℕ} (k : Fin (cubeCount (L : ℕ) R)) :
    ((k : ℕ) + 1) * R ≤ (L : ℕ) :=
  le_trans (Nat.mul_le_mul_right R k.2) (cubeCount_mul_le R)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
variable {N : ℕ}

/-- `‖D^i f(U)‖ ≤ ‖f‖_{C^j}` for `i ≤ j`, in `ℝ≥0∞`. -/
theorem nnnorm_derivX_le_cNorm {R : Type} [CommRing R] [DecidableEq R]
    (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (U : Field R (SU N)) {i j : ℕ} (hij : i ≤ j) :
    (‖derivX f X U i‖₊ : ℝ≥0∞) ≤ cNorm f X j :=
  ((le_iSup (fun U => (‖derivX f X U i‖₊ : ℝ≥0∞)) U : _ ≤ supDeriv f X i)).trans
    (le_iSup₂ (f := fun i (_ : i ∈ Finset.range (j + 1)) => supDeriv f X i) i
      (Finset.mem_range.2 (by omega)))

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow

/-- The fine links read by `T̄` at the coarse link `f`. -/
def readSet (p : BlockParams) (f : Link ℤ) : Finset (Link ℤ) :=
  (((Fintype.piFinset fun _ : Fin p.r => centredCube p.b) ×ˢ Finset.range p.b).image
      (fun cj => (coarseZ p.b f.1 + ∑ k, cj.1 k + (cj.2 : ℤ) • unit f.2, f.2)) ∪
    (ballLinks (p.R₀ * p.b)).image (fun g => (g.1 + coarseZ p.b f.tgt, g.2))) ∪
    (ballLinks (p.R₀ * p.b)).image (fun g => (g.1 + coarseZ p.b f.1, g.2))

theorem Tb_congr (p : BlockParams) {A A' : Field ℤ ℝ} (f : Link ℤ)
    (h : ∀ e ∈ readSet p f, A e = A' e) : p.Tb A f = p.Tb A' f := by
  unfold BlockParams.Tb TbarM
  have h1 : ∀ c ∈ Fintype.piFinset (fun _ : Fin p.r => centredCube p.b), ∀ j ∈ Finset.range p.b,
      A (coarseZ p.b f.1 + ∑ k, c k + (j : ℤ) • unit f.2, f.2) =
        A' (coarseZ p.b f.1 + ∑ k, c k + (j : ℤ) • unit f.2, f.2) := fun c hc j hj =>
    h _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨(c, j), Finset.mem_product.2 ⟨hc, hj⟩, rfl⟩)))
  have h2 : ∀ g ∈ ballLinks (p.R₀ * p.b), A (g.1 + coarseZ p.b f.tgt, g.2) =
      A' (g.1 + coarseZ p.b f.tgt, g.2) := fun g hg =>
    h _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨g, hg, rfl⟩)))
  have h3 : ∀ g ∈ ballLinks (p.R₀ * p.b), A (g.1 + coarseZ p.b f.1, g.2) =
      A' (g.1 + coarseZ p.b f.1, g.2) := fun g hg =>
    h _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨g, hg, rfl⟩))
  have e1 := Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun j hj => h1 c hc j hj
  have e2 : ∑ g ∈ ballLinks (p.R₀ * p.b), p.ψ g • A (g.1 + coarseZ p.b f.tgt, g.2) =
      ∑ g ∈ ballLinks (p.R₀ * p.b), p.ψ g • A' (g.1 + coarseZ p.b f.tgt, g.2) :=
    Finset.sum_congr rfl fun g hg => by rw [h2 g hg]
  have e3 : ∑ g ∈ ballLinks (p.R₀ * p.b), p.ψ g • A (g.1 + coarseZ p.b f.1, g.2) =
      ∑ g ∈ ballLinks (p.R₀ * p.b), p.ψ g • A' (g.1 + coarseZ p.b f.1, g.2) :=
    Finset.sum_congr rfl fun g hg => by rw [h3 g hg]
  rw [e1, e2, e3]

/-- `T̄` at a coarse link as a linear functional of the fine field. -/
def TbL (p : BlockParams) (f : Link ℤ) : (Field ℤ ℝ) →ₗ[ℝ] ℝ where
  toFun A := p.Tb A f
  map_add' A A' := by
    simp only [BlockParams.Tb, TbarM, Pi.add_apply, smul_eq_mul, Finset.sum_add_distrib, mul_add]
    ring
  map_smul' a A := by
    have e1 : ∀ (s : Finset (Link ℤ)) (F : Link ℤ → ℝ),
        ∑ x ∈ s, p.ψ x * (a * F x) = a * ∑ x ∈ s, p.ψ x * F x := by
      intro s F; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∀ (s : Finset (Fin p.r → Pt ℤ)) (t : Finset ℕ) (F : (Fin p.r → Pt ℤ) → ℕ → ℝ),
        ∑ x ∈ s, ∑ y ∈ t, a * F x y = a * ∑ x ∈ s, ∑ y ∈ t, F x y := by
      intro s t F; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
    simp only [BlockParams.Tb, TbarM, Pi.smul_apply, smul_eq_mul (α := ℝ), RingHom.id_apply, e1, e2]
    ring

theorem Tb_eq_sum (p : BlockParams) (A : Field ℤ ℝ) (f : Link ℤ) :
    p.Tb A f = ∑ e ∈ readSet p f, p.TbKern f e * A e := by
  classical
  have hA : p.Tb A f = p.Tb (∑ e ∈ readSet p f, A e • (Pi.single e (1 : ℝ) : Field ℤ ℝ)) f := by
    refine Tb_congr p f fun e he => ?_
    rw [Finset.sum_apply, Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      simp [Ne.symm hne]
    · intro h; exact absurd he h
  rw [hA]
  have := map_sum (TbL p f) (fun e => A e • (Pi.single e (1 : ℝ) : Field ℤ ℝ)) (readSet p f)
  simp only [TbL, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [this]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h2 := (TbL p f).map_smul (A e) (Pi.single e (1 : ℝ) : Field ℤ ℝ)
  simp only [TbL, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at h2
  rw [h2, BlockParams.TbKern, mul_comm]

theorem Tb_zero (p : BlockParams) (f : Link ℤ) : p.Tb 0 f = 0 := by
  have := (TbL p f).map_zero
  simpa [TbL] using this

theorem TbKern_eq_zero (p : BlockParams) {f e : Link ℤ} (he : e ∉ readSet p f) :
    p.TbKern f e = 0 := by
  classical
  unfold BlockParams.TbKern
  rw [← Tb_zero p f]
  refine Tb_congr p f fun e' he' => ?_
  have : e' ≠ e := fun h => he (h ▸ he')
  simp [this]

/-- `T̄A(f)` as a sum over all fine links (finitely many nonzero terms). -/
theorem Tb_eq_tsum (p : BlockParams) (A : Field ℤ ℝ) (f : Link ℤ) :
    p.Tb A f = ∑' e, p.TbKern f e * A e := by
  rw [Tb_eq_sum, tsum_eq_sum]
  intro e he
  rw [TbKern_eq_zero p he, zero_mul]

theorem Tb_shift (p : BlockParams) (A : Field ℤ ℝ) (f : Link ℤ) (v : Pt ℤ) :
    p.Tb A (f.1 + v, f.2) = p.Tb (fun g => A (g.1 + coarseZ p.b v, g.2)) f := by
  unfold BlockParams.Tb TbarM
  have ht : Link.tgt ((f.1 + v, f.2) : Link ℤ) = f.tgt + v := by
    simp only [Link.tgt]; abel
  rw [ht, YMFlow.Lib.Misc.coarseZ_add, YMFlow.Lib.Misc.coarseZ_add]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2
    ext i; simp only [Pi.add_apply]; ring
  · congr 1
    · refine Finset.sum_congr rfl fun g _ => ?_
      congr 3
      ext i; simp only [Pi.add_apply]; ring
    · refine Finset.sum_congr rfl fun g _ => ?_
      congr 3
      ext i; simp only [Pi.add_apply]; ring

theorem TbKern_shift (p : BlockParams) (f e : Link ℤ) (v : Pt ℤ) :
    p.TbKern (f.1 + v, f.2) (e.1 + coarseZ p.b v, e.2) = p.TbKern f e := by
  classical
  unfold BlockParams.TbKern
  rw [Tb_shift]
  congr 1
  funext g
  simp only [Pi.single_apply, Prod.mk.injEq, add_left_inj]
  rcases g with ⟨x, i⟩
  rcases e with ⟨y, j⟩
  simp only [Prod.mk.injEq]

/-- The range of `T̄`: `T̄(f,e) ≠ 0` only if `|e - b f| ≤ RT`. -/
def RT (p : BlockParams) : ℕ := p.r * p.b + p.R₀ * p.b + p.b

theorem abs_ball_le {ρ : ℕ} {g : Link ℤ} (hg : g ∈ ballLinks ρ) (i : Dir) : |g.1 i| ≤ (ρ : ℤ) := by
  unfold ballLinks at hg
  have h1 := (Finset.mem_product.1 hg).1
  have h2 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h1 i)
  rw [abs_le]; exact h2

theorem readSet_dist (p : BlockParams) {f e : Link ℤ} (he : e ∈ readSet p f) :
    pdist e.1 (coarseZ p.b f.1) ≤ RT p := by
  unfold readSet at he
  refine YMFlow.Lib.LatticeSym.pdist_le_of fun i => ?_
  have hb : (0 : ℤ) ≤ p.b := by positivity
  rcases Finset.mem_union.1 he with he | he
  · rcases Finset.mem_union.1 he with he | he
    · obtain ⟨⟨c, j⟩, hcj, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨hc, hj⟩ := Finset.mem_product.1 hcj
      have h1 := YMFlow.Lib.OneStep.abs_sum_centred_le p c hc i
      have h2 := YMFlow.Lib.Misc.abs_unit_le f.2 i
      have hj' : (j : ℤ) < p.b := by exact_mod_cast Finset.mem_range.1 hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      have h3 : |(j : ℤ) * (unit f.2 : Pt ℤ) i| ≤ p.b := by
        rw [abs_mul]
        have : |(j : ℤ)| ≤ p.b := by rw [abs_of_nonneg (by positivity)]; omega
        nlinarith [abs_nonneg ((j : ℤ)), abs_nonneg ((unit f.2 : Pt ℤ) i)]
      have e1 : coarseZ p.b f.1 i + ∑ k, c k i + (j : ℤ) * (unit f.2 : Pt ℤ) i - coarseZ p.b f.1 i =
          ∑ k, c k i + (j : ℤ) * (unit f.2 : Pt ℤ) i := by ring
      rw [e1, RT]
      refine (abs_add_le _ _).trans ?_
      push_cast
      push_cast at h1
      nlinarith [Nat.zero_le (p.R₀ * p.b)]
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 he
      have h1 := abs_ball_le hg i
      have h2 := YMFlow.Lib.Misc.abs_unit_le f.2 i
      simp only [Pi.add_apply, coarseZ, Link.tgt]
      have e1 : g.1 i + (p.b : ℤ) * (f.1 i + (unit f.2 : Pt ℤ) i) - (p.b : ℤ) * f.1 i =
          g.1 i + (p.b : ℤ) * (unit f.2 : Pt ℤ) i := by ring
      rw [e1, RT]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hb]
      push_cast
      push_cast at h1
      nlinarith [Nat.zero_le (p.r * p.b)]
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 he
    have h1 := abs_ball_le hg i
    simp only [Pi.add_apply, coarseZ, add_sub_cancel_right]
    rw [RT]
    push_cast
    push_cast at h1
    nlinarith [Nat.zero_le (p.r * p.b)]

theorem TbKern_ne_zero_dist (p : BlockParams) {f e : Link ℤ} (h : p.TbKern f e ≠ 0) :
    pdist e.1 (coarseZ p.b f.1) ≤ RT p := by
  by_contra hc
  exact h (TbKern_eq_zero p fun he => hc (readSet_dist p he))

/-- A bound for the entries of `T̄`. -/
def Ct (p : BlockParams) : ℝ := ∑ i : Dir, ∑ e ∈ readSet p ((0 : Pt ℤ), i), |p.TbKern ((0 : Pt ℤ), i) e|

theorem TbKern_eq_origin (p : BlockParams) (f e : Link ℤ) :
    p.TbKern f e = p.TbKern ((0 : Pt ℤ), f.2) (e.1 - coarseZ p.b f.1, e.2) := by
  have := TbKern_shift p ((0 : Pt ℤ), f.2) (e.1 - coarseZ p.b f.1, e.2) f.1
  simp only [zero_add, sub_add_cancel] at this
  rw [← this]

theorem abs_TbKern_le (p : BlockParams) (f e : Link ℤ) : |p.TbKern f e| ≤ Ct p := by
  classical
  rw [TbKern_eq_origin]
  set e' : Link ℤ := (e.1 - coarseZ p.b f.1, e.2)
  have hnn : ∀ i, 0 ≤ ∑ e ∈ readSet p ((0 : Pt ℤ), i), |p.TbKern ((0 : Pt ℤ), i) e| :=
    fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases he : e' ∈ readSet p ((0 : Pt ℤ), f.2)
  · calc |p.TbKern ((0 : Pt ℤ), f.2) e'|
        ≤ ∑ e ∈ readSet p ((0 : Pt ℤ), f.2), |p.TbKern ((0 : Pt ℤ), f.2) e| :=
          Finset.single_le_sum (f := fun e => |p.TbKern ((0 : Pt ℤ), f.2) e|)
            (fun _ _ => abs_nonneg _) he
      _ ≤ Ct p := Finset.single_le_sum (f := fun i => ∑ e ∈ readSet p ((0 : Pt ℤ), i),
            |p.TbKern ((0 : Pt ℤ), i) e|) (fun i _ => hnn i) (Finset.mem_univ f.2)
  · rw [TbKern_eq_zero p he, abs_zero]
    exact Finset.sum_nonneg fun i _ => hnn i

theorem Ct_nonneg (p : BlockParams) : 0 ≤ Ct p :=
  (abs_nonneg _).trans (abs_TbKern_le p ((0 : Pt ℤ), 0) ((0 : Pt ℤ), 0))

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open MeasureTheory

theorem map_mul_equivariant {ι G Ω' : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableSpace Ω'] (ν : Measure (ι → G)) (μ : Measure Ω') [SFinite ν] [SFinite μ]
    (T : (ι → G) → (ι → G)) (hT : Measurable T)
    (c : (ι → G) → (ι → G) → (ι → G)) (hc : Measurable (Function.uncurry c))
    (hcν : ∀ X, ν.map (c X) = ν) (hTmul : ∀ X ζ, T (ζ * X) = c X ζ * T X)
    (Q1 Q2 : Ω' → ι → G) (h1 : Measurable Q1) (h2 : Measurable Q2)
    (hQ : μ.map (fun ω => T (Q1 ω)) = μ.map Q2) :
    ((ν.prod μ).map (fun p => p.1 * Q1 p.2)).map T =
      (ν.prod μ).map (fun p => p.1 * Q2 p.2) := by
  have hmul : Measurable (fun q : (ι → G) × (ι → G) => q.1 * q.2) := measurable_mul
  have hTQ : Measurable fun ω => T (Q1 ω) := hT.comp h1
  -- the skew product
  have hsk : MeasurePreserving (fun p : Ω' × (ι → G) => (p.1, c (Q1 p.1) p.2)) (μ.prod ν)
      (μ.prod ν) :=
    MeasurePreserving.skew_product (MeasurePreserving.id μ)
      (g := fun ω ζ => c (Q1 ω) ζ)
      (hc.comp ((h1.comp measurable_fst).prodMk measurable_snd))
      (Filter.Eventually.of_forall fun ω => hcν _)
  have hSk : MeasurePreserving (fun p : (ι → G) × Ω' => (c (Q1 p.2) p.1, p.2)) (ν.prod μ)
      (ν.prod μ) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := ν)).comp
      (hsk.comp (Measure.measurePreserving_swap (μ := ν) (ν := μ)))
  have e1 : ((ν.prod μ).map (fun p => p.1 * Q1 p.2)).map T =
      (ν.prod μ).map (fun p : (ι → G) × Ω' => T (p.1 * Q1 p.2)) := by
    have hm1 : Measurable (fun p : (ι → G) × Ω' => p.1 * Q1 p.2) :=
      measurable_fst.mul (h1.comp measurable_snd)
    rw [Measure.map_map hT hm1]
    rfl
  have e2 : (fun p : (ι → G) × Ω' => T (p.1 * Q1 p.2)) =
      (fun p : (ι → G) × Ω' => p.1 * T (Q1 p.2)) ∘ (fun p => (c (Q1 p.2) p.1, p.2)) := by
    funext p
    simp [hTmul]
  have hΦ : Measurable fun p : (ι → G) × Ω' => p.1 * T (Q1 p.2) :=
    measurable_fst.mul (hTQ.comp measurable_snd)
  have e3 : (ν.prod μ).map (fun p : (ι → G) × Ω' => p.1 * T (Q1 p.2)) =
      (ν.prod μ).map (fun p => p.1 * Q2 p.2) := by
    have hpm : (ν.prod μ).map (Prod.map id (fun ω => T (Q1 ω))) =
        (ν.prod μ).map (Prod.map id Q2) := by
      rw [← Measure.map_prod_map ν μ measurable_id hTQ, ← Measure.map_prod_map ν μ measurable_id h2,
        Measure.map_id, hQ]
    have f1 : (fun p : (ι → G) × Ω' => p.1 * T (Q1 p.2)) =
        (fun q : (ι → G) × (ι → G) => q.1 * q.2) ∘ Prod.map id (fun ω => T (Q1 ω)) := rfl
    have f2 : (fun p : (ι → G) × Ω' => p.1 * Q2 p.2) =
        (fun q : (ι → G) × (ι → G) => q.1 * q.2) ∘ Prod.map id Q2 := rfl
    rw [f1, f2, ← Measure.map_map hmul (measurable_id.prodMap hTQ),
      ← Measure.map_map hmul (measurable_id.prodMap h2), hpm]
  rw [e1, e2, ← Measure.map_map hΦ hSk.measurable, hSk.map_eq, e3]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open MeasureTheory
open scoped ENNReal
variable {N : ℕ}

theorem map_withDensity_of_invariant {α : Type} [MeasurableSpace α] (μ : Measure α) (T : α → α)
    (hT : Measurable T) (hμ : μ.map T = μ) (w : α → ℝ≥0∞) (hw : Measurable w)
    (hwT : ∀ x, w (T x) = w x) : (μ.withDensity w).map T = μ.withDensity w := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    ← lintegral_indicator (hT hs), ← lintegral_indicator hs]
  have : ∀ x, (T ⁻¹' s).indicator w x = s.indicator w (T x) := fun x => by
    by_cases h : T x ∈ s <;> simp [Set.indicator, h, hwT]
  simp_rw [this]
  rw [← lintegral_map (hw.indicator hs) hT, hμ]

/-- The bundle of the maps of one link which preserve Haar measure and `ρ`. -/
def Good (T : SU N → SU N) : Prop :=
  Measurable T ∧ (haarSU N).map T = haarSU N ∧ ∀ v, rho (T v) = rho v

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.Good

open MeasureTheory
open scoped ENNReal
variable {N : ℕ}

theorem comp {S T : SU N → SU N} (hS : Good S) (hT : Good T) : Good (S ∘ T) := by
  refine ⟨hS.1.comp hT.1, ?_, fun v => by simp [Function.comp, hS.2.2, hT.2.2]⟩
  rw [← Measure.map_map hS.1 hT.1, hT.2.1, hS.2.1]

end YMFlow.Lib.Resolvent.Good

namespace YMFlow.Lib.Resolvent

open MeasureTheory
open scoped ENNReal
variable {N : ℕ}

theorem good_conj (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (a : SU N) :
    Good (fun v : SU N => a * v * a⁻¹) := by
  refine ⟨by fun_prop, ?_, fun v => YMFlow.Lib.Haar.rho_conj a v⟩
  have : (fun v : SU N => a * v * a⁻¹) = (fun v => v * a⁻¹) ∘ (fun v => a * v) := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), hl, hr]

theorem good_inv (hi : (haarSU N).map (·⁻¹) = haarSU N) : Good (fun v : SU N => v⁻¹) :=
  ⟨by fun_prop, hi, YMFlow.Lib.Misc.rho_inv⟩

theorem noiseLaw_map_good {T : SU N → SU N} (hT : Good T) (γ : ℝ) :
    (noiseLaw N γ).map T = noiseLaw N γ := by
  unfold noiseLaw
  simp only
  rw [Measure.map_smul]
  congr 1
  refine map_withDensity_of_invariant _ T hT.1 hT.2.1 _ ?_ ?_
  · exact Measurable.ennreal_ofReal ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_rho N))).measurable)
  · intro x
    simp [hT.2.2]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open MeasureTheory

theorem pi_perm_map {ι G : Type} [Fintype ι] [MeasurableSpace G] (ν : Measure G) [SigmaFinite ν]
    (σ : ι ≃ ι) (τ : ι → G → G) (hτ : ∀ e, Measurable (τ e)) (hν : ∀ e, ν.map (τ e) = ν) :
    (Measure.pi fun _ : ι => ν).map (fun ζ e => τ e (ζ (σ e))) = Measure.pi fun _ : ι => ν := by
  have hm : Measurable (fun (ζ : ι → G) e => τ e (ζ (σ e))) :=
    measurable_pi_lambda _ fun e => (hτ e).comp (measurable_pi_apply (σ e))
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun (ζ : ι → G) e => τ e (ζ (σ e))) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => τ (σ.symm i) ⁻¹' s (σ.symm i) := by
    ext ζ
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i
      simpa using h (σ.symm i)
    · intro h e
      simpa using h (σ e)
  rw [this, Measure.pi_pi]
  have h2 : ∀ i, ν (τ (σ.symm i) ⁻¹' s (σ.symm i)) = ν (s (σ.symm i)) := fun i => by
    rw [← Measure.map_apply (hτ _) (hs _), hν]
  simp_rw [h2]
  exact Equiv.prod_comp σ.symm (fun i => ν (s i))

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal

theorem pdist_translate_ge (L : ℕ+) (x y v : Pt ℤ) (hv : v ≠ 0) :
    (L : ℕ) ≤ pdist x (y + (L : ℤ) • v) + pdist x y := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have h1 : CoordAbs.cabs (x i - (y + (L : ℤ) • v) i) ≤ pdist x (y + (L : ℤ) • v) :=
    Finset.le_sup (f := fun i => CoordAbs.cabs (x i - (y + (L : ℤ) • v) i)) (Finset.mem_univ i)
  have h2 : CoordAbs.cabs (x i - y i) ≤ pdist x y :=
    Finset.le_sup (f := fun i => CoordAbs.cabs (x i - y i)) (Finset.mem_univ i)
  change Int.natAbs _ ≤ _ at h1
  change Int.natAbs _ ≤ _ at h2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  have h3 : (L : ℕ) ≤ Int.natAbs ((L : ℤ) * v i) := by
    rw [Int.natAbs_mul]
    have : 1 ≤ Int.natAbs (v i) := Int.natAbs_pos.2 hi
    simp only [Int.natAbs_natCast]
    nlinarith
  have h4 : Int.natAbs ((L : ℤ) * v i) ≤ Int.natAbs (x i - (y i + (L : ℤ) * v i)) +
      Int.natAbs (x i - y i) := by
    have := Int.natAbs_sub_le (x i - y i) (x i - (y i + (L : ℤ) * v i))
    have e : x i - y i - (x i - (y i + (L : ℤ) * v i)) = (L : ℤ) * v i := by ring
    rw [e] at this
    omega
  omega

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
variable {R : Type} [CommRing R] {N : ℕ}

theorem pathPt_zero (o : Pt R) (z : Pt ℤ) : pathPt o z 0 = o := by
  simp [pathPt]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]

/-- `((∫⁻ Z^p dμ)/c)^{1/p}`. -/
def Qp (μ : Measure X) (c : ℝ≥0∞) (p : ℝ) (Z : X → ℝ≥0∞) : ℝ≥0∞ :=
  ((∫⁻ x, Z x ^ p ∂μ) / c) ^ (1 / p)

theorem Qp_mono (μ : Measure X) (c : ℝ≥0∞) {p : ℝ} (hp : 0 < p) {Z Z' : X → ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, Z x ≤ Z' x) : Qp μ c p Z ≤ Qp μ c p Z' := by
  unfold Qp
  refine ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (lintegral_mono_ae (h.mono fun x hx =>
    ENNReal.rpow_le_rpow hx hp.le)) _) (by positivity)

theorem Qp_eq (μ : Measure X) (c : ℝ≥0∞) {p : ℝ} (hp : 0 < p) (Z : X → ℝ≥0∞) :
    Qp μ c p Z = (∫⁻ x, Z x ^ p ∂μ) ^ (1 / p) / c ^ (1 / p) := by
  unfold Qp
  rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity)]

theorem Qp_add (μ : Measure X) (c : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) {Z Z' : X → ℝ≥0∞}
    (hZ : AEMeasurable Z μ) (hZ' : AEMeasurable Z' μ) :
    Qp μ c p (fun x => Z x + Z' x) ≤ Qp μ c p Z + Qp μ c p Z' := by
  have hp0 : 0 < p := by linarith
  rw [Qp_eq μ c hp0, Qp_eq μ c hp0, Qp_eq μ c hp0, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  exact ENNReal.lintegral_Lp_add_le hZ hZ' hp

theorem Qp_sum {ι : Type*} (μ : Measure X) (c : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) (T : Finset ι)
    {Z : ι → X → ℝ≥0∞} (hZ : ∀ i ∈ T, AEMeasurable (Z i) μ) :
    Qp μ c p (fun x => ∑ i ∈ T, Z i x) ≤ ∑ i ∈ T, Qp μ c p (Z i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have hp0 : 0 < p := by linarith
    simp [Qp, ENNReal.zero_rpow_of_pos hp0, hp0]
  | insert i T hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hm : AEMeasurable (fun x => ∑ j ∈ T, Z j x) μ :=
      Finset.aemeasurable_fun_sum _ fun j hj => hZ j (Finset.mem_insert_of_mem hj)
    exact (Qp_add μ c hp (hZ i (Finset.mem_insert_self i T)) hm).trans
      (add_le_add le_rfl (ih fun j hj => hZ j (Finset.mem_insert_of_mem hj)))

theorem Qp_const_mul (μ : Measure X) (c : ℝ≥0∞) {p : ℝ} (hp : 0 < p) (k : ℝ≥0∞) (hk : k ≠ ⊤)
    (Z : X → ℝ≥0∞) : Qp μ c p (fun x => k * Z x) = k * Qp μ c p Z := by
  unfold Qp
  have h1 : ∀ x, (k * Z x) ^ p = k ^ p * Z x ^ p := fun x => ENNReal.mul_rpow_of_nonneg _ _ hp.le
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hk), mul_div_assoc,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one]

theorem Qp_const (μ : Measure X) {p : ℝ} (hp : 0 < p) (hc0 : μ Set.univ ≠ 0)
    (hct : μ Set.univ ≠ ⊤) (k : ℝ≥0∞) : Qp μ (μ Set.univ) p (fun _ => k) = k := by
  unfold Qp
  rw [lintegral_const, mul_div_assoc, ENNReal.div_self hc0 hct, mul_one, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- From a bound of the `p`-th power. -/
theorem Qp_le_of_pow {μ : Measure X} {c : ℝ≥0∞} {p : ℝ} (hp : 0 < p) {Z : X → ℝ≥0∞} {M : ℝ}
    (hM : 0 ≤ M) (h : (∫⁻ x, Z x ^ p ∂μ) / c ≤ ENNReal.ofReal M) :
    Qp μ c p Z ≤ ENNReal.ofReal (M ^ (1 / p)) := by
  unfold Qp
  rw [← ENNReal.ofReal_rpow_of_nonneg hM (by positivity)]
  exact ENNReal.rpow_le_rpow h (by positivity)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter Asymptotics
universe u v
variable {ι : Type v} {F : Type u} [NormedAddCommGroup F]

open Classical in
/-- The element of `ℓ∞` with the coordinates `v` (`0` if `v` is unbounded). -/
def lpOf (v : ι → F) : lp (fun _ : ι => F) ∞ := if h : Memℓp v ∞ then ⟨v, h⟩ else 0

theorem memℓp_of_bound {v : ι → F} {M : ℝ} (h : ∀ i, ‖v i‖ ≤ M) : Memℓp v ∞ :=
  memℓp_infty ⟨M, by rintro _ ⟨i, rfl⟩; exact h i⟩

theorem lpOf_eq {v : ι → F} (h : Memℓp v ∞) : lpOf v = ⟨v, h⟩ := by
  rw [lpOf, dif_pos h]

theorem lpOf_apply {v : ι → F} (h : Memℓp v ∞) (i : ι) : lpOf v i = v i := by
  rw [lpOf_eq h]

theorem norm_lpOf_le {v : ι → F} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, ‖v i‖ ≤ M) : ‖lpOf v‖ ≤ M := by
  refine lp.norm_le_of_forall_le hM fun i => ?_
  rw [lpOf_apply (memℓp_of_bound h)]
  exact h i

theorem lpOf_sub {v w : ι → F} (hv : Memℓp v ∞) (hw : Memℓp w ∞) :
    lpOf v - lpOf w = lpOf (v - w) := by
  apply lp.ext
  funext i
  rw [lp.coeFn_sub, Pi.sub_apply, lpOf_apply hv, lpOf_apply hw, lpOf_apply (hv.sub hw)]
  rfl

theorem lpOf_add {v w : ι → F} (hv : Memℓp v ∞) (hw : Memℓp w ∞) :
    lpOf v + lpOf w = lpOf (v + w) := by
  apply lp.ext
  funext i
  rw [lp.coeFn_add, Pi.add_apply, lpOf_apply hv, lpOf_apply hw, lpOf_apply (hv.add hw)]
  rfl

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter Asymptotics
universe u v
variable {ι : Type v} {F : Type u} [NormedAddCommGroup F]
variable [NormedSpace ℝ F]

theorem lpOf_smul {v : ι → F} (hv : Memℓp v ∞) (c : ℝ) : c • lpOf v = lpOf (c • v) := by
  apply lp.ext
  funext i
  rw [lp.coeFn_smul, Pi.smul_apply, lpOf_apply hv, lpOf_apply (hv.const_smul c)]
  rfl

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter Asymptotics
universe u v
variable {ι : Type v} {F : Type u} [NormedAddCommGroup F]
variable [NormedSpace ℝ F]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem memℓp_eval (u : lp (fun _ : ι => E →L[ℝ] F) ∞) (h : E) : Memℓp (fun i => u i h) ∞ :=
  memℓp_of_bound fun i => ((u i).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero u i) (norm_nonneg h))

/-- Evaluation of a bounded family of linear maps, as a linear map into `ℓ∞`. -/
def lpEvalLin : lp (fun _ : ι => E →L[ℝ] F) ∞ →ₗ[ℝ] E →ₗ[ℝ] lp (fun _ : ι => F) ∞ where
  toFun u :=
    { toFun := fun h => lpOf fun i => u i h
      map_add' := fun h h' => by
        rw [lpOf_add (memℓp_eval u h) (memℓp_eval u h')]
        congr 1
        funext i
        exact map_add _ _ _
      map_smul' := fun c h => by
        rw [RingHom.id_apply, lpOf_smul (memℓp_eval u h)]
        congr 1
        funext i
        exact map_smul _ _ _ }
  map_add' := fun u u' => by
    apply LinearMap.ext
    intro h
    change lpOf (fun i => (u + u') i h) = lpOf (fun i => u i h) + lpOf (fun i => u' i h)
    rw [lpOf_add (memℓp_eval u h) (memℓp_eval u' h)]
    rfl
  map_smul' := fun c u => by
    apply LinearMap.ext
    intro h
    change lpOf (fun i => (c • u) i h) = c • lpOf (fun i => u i h)
    rw [lpOf_smul (memℓp_eval u h)]
    rfl

/-- Evaluation of a bounded family of linear maps, `u ↦ (h ↦ (u_i h)_i)`, of norm at most one. -/
def lpEval : lp (fun _ : ι => E →L[ℝ] F) ∞ →L[ℝ] E →L[ℝ] lp (fun _ : ι => F) ∞ :=
  LinearMap.mkContinuous₂ lpEvalLin 1 fun u h => by
    rw [one_mul]
    exact norm_lpOf_le (by positivity) fun i => ((u i).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero u i) (norm_nonneg h))

theorem lpEval_apply (u : lp (fun _ : ι => E →L[ℝ] F) ∞) (h : E) :
    lpEval u h = lpOf fun i => u i h := rfl

theorem norm_lpEval_le : ‖(lpEval : lp (fun _ : ι => E →L[ℝ] F) ∞ →L[ℝ] _)‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter Asymptotics
universe u v
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem norm_sub_le_of_segment {x y z : E} (hz : z ∈ segment ℝ x y) : ‖z - x‖ ≤ ‖y - x‖ := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- The derivative is Lipschitz on a ball where the second derivative is bounded. -/
theorem fderiv_lip {f : E → F} {x : E} {δ M : ℝ}
    (hd : ∀ z ∈ Metric.ball x δ, ContDiffAt ℝ 2 f z)
    (hM : ∀ z ∈ Metric.ball x δ, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) {z w : E}
    (hz : z ∈ Metric.ball x δ) (hw : w ∈ Metric.ball x δ) :
    ‖fderiv ℝ f w - fderiv ℝ f z‖ ≤ M * ‖w - z‖ := by
  refine (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ f)
    (fun v hv => ?_) (fun v hv => ?_) hz hw
  · have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) v := (hd v hv).fderiv_right (m := 1) (by norm_num)
    exact h1.differentiableAt (by norm_num)
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hM v hv

/-- The Taylor remainder of order one on a ball where the second derivative is bounded. -/
theorem taylor1_bound {f : E → F} {x : E} {δ M : ℝ}
    (hd : ∀ z ∈ Metric.ball x δ, ContDiffAt ℝ 2 f z)
    (hM : ∀ z ∈ Metric.ball x δ, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) {y : E}
    (hy : y ∈ Metric.ball x δ) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := by
  have hx : x ∈ Metric.ball x δ := Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg hy)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  have hseg : segment ℝ x y ⊆ Metric.ball x δ := (convex_ball x δ).segment_subset hx hy
  set φ : E → F := fun z => f z - fderiv ℝ f x z with hφ
  have hdφ : ∀ z ∈ Metric.ball x δ,
      HasFDerivAt φ (fderiv ℝ f z - fderiv ℝ f x) z := fun z hz =>
    (((hd z hz).differentiableAt (by norm_num)).hasFDerivAt).sub (fderiv ℝ f x).hasFDerivAt
  have h := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (f := φ)
    (C := M * ‖y - x‖) (fun z hz => (hdφ z (hseg hz)).differentiableAt)
    (fun z hz => by
      rw [(hdφ z (hseg hz)).fderiv]
      exact (fderiv_lip hd hM hx (hseg hz)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_segment hz) hM0))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have he : φ y - φ x = f y - f x - fderiv ℝ f x (y - x) := by
    simp only [hφ, map_sub]
    abel
  rw [← he]
  calc ‖φ y - φ x‖ ≤ M * ‖y - x‖ * ‖y - x‖ := h
    _ = M * ‖y - x‖ ^ 2 := by ring

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter Asymptotics
universe u v
variable {ι : Type v} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The value of the family at `x` (`ℓ∞`). -/
abbrev famLp {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ι → E → F) (x : E) :
    lp (fun _ : ι => F) ∞ :=
  lpOf fun i => f i x

theorem famLp_lip {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ι → E → F)
    {x : E} {δ M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ i, ∀ z ∈ Metric.ball x δ, DifferentiableAt ℝ (f i) z)
    (hv : ∀ i, ∀ z ∈ Metric.ball x δ, ‖f i z‖ ≤ M)
    (hb : ∀ i, ∀ z ∈ Metric.ball x δ, ‖fderiv ℝ (f i) z‖ ≤ M) {y : E}
    (hy : y ∈ Metric.ball x δ) : ‖famLp f y - famLp f x‖ ≤ M * ‖y - x‖ := by
  have hx : x ∈ Metric.ball x δ := Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg hy)
  rw [famLp, famLp, lpOf_sub (memℓp_of_bound fun i => hv i y hy) (memℓp_of_bound fun i => hv i x hx)]
  exact norm_lpOf_le (by positivity) fun i =>
    (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le (fun z hz => hd i z hz)
      (fun z hz => hb i z hz) hx hy

end YMFlow.Lib.Resolvent
