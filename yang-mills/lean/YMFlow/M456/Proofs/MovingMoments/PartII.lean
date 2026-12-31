module

public import YMFlow.M456.Statements.Local
public import YMFlow.M456.Proofs.MovingMoments.Prob
public import YMFlow.M456.Proofs.MovingMoments.Steps
public import YMFlow.M456.Proofs.MovingMoments.Smooth
public import YMFlow.Lib.Torus.PA1
public import YMFlow.Lib.Haar.Haar05
public import Mathlib.Algebra.BigOperators.Ring.List
public import YMFlow.Lib.Misc.XR1
public import YMFlow.Lib.SUChart.XR1

/-!
# l.movingmoments, part (ii) (13:297)

With the plaquettes `p_s` and signs `ε_s` of `rootSteps` for the links `e`, `e'` of `Y_R`:
* the Gaussian side: `((𝒲₀A)_e·ξ) = Σ_s ε_s ⟨f_{p_s,ξ}, A⟩` (x.sixth, the last clause of `TreeClaims`);
* the side of `μ_m`: `Z_e·ξ` is `Σ_s ε_s Z_{p_s}·ξ` up to the error of (e.rootcurl) in `L³`;
* with part (i) for the pairs `(p_s, p'_{s'})`, at most `(4R)²` of them, the two moments differ by at most
  `2ρ(B + ρ) + (4R)²ε`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456

variable {N : ℕ} {L : ℕ+}

/-! ## Sums over lists -/

section Lists

variable {β : Type}

theorem list_sum_mul_sum (l l' : List β) (f g : β → ℝ) :
    (l.map f).sum * (l'.map g).sum = (l.map fun s => (l'.map fun s' => f s * g s').sum).sum := by
  rw [← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [List.sum_map_mul_left]

theorem list_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (l : List β) (F : β → Ω → ℝ)
    (h : ∀ s ∈ l, Integrable (F s) μ) :
    Integrable (fun x => (l.map fun s => F s x).sum) μ ∧
      ∫ x, (l.map fun s => F s x).sum ∂μ = (l.map fun s => ∫ x, F s x ∂μ).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    obtain ⟨i1, e1⟩ := ih fun t ht => h t (List.mem_cons_of_mem s ht)
    have i0 := h s List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    refine ⟨i0.add i1, ?_⟩
    rw [integral_add i0 i1, e1]

end Lists

/-! ## The Gaussian side -/

/-- The links of the plaquettes of a list. -/
def plaqLinks (l : List (Plaq ℤ × ℤ)) : Finset (Link ℤ) :=
  l.toFinset.biUnion fun s => Finset.univ.image s.1.links

theorem curlTest_eq_zero_of {l : List (Plaq ℤ × ℤ)} {s : Plaq ℤ × ℤ} (hs : s ∈ l) {f : Link ℤ}
    (hf : f ∉ plaqLinks l) : curlTest s.1 f = 0 :=
  YMFlow.Lib.Torus.curlTest_support _ _ fun h => hf (Finset.mem_biUnion.mpr
    ⟨s, List.mem_toFinset.mpr hs, h⟩)

theorem finset_sum_list (T : Finset (Link ℤ)) (l : List (Plaq ℤ × ℤ)) (g : Plaq ℤ × ℤ → Link ℤ → ℝ) :
    ∑ f ∈ T, (l.map fun s => g s f).sum = (l.map fun s => ∑ f ∈ T, g s f).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- `⟨f_{q,ξ}, A⟩` as a finite sum over a set containing the links of `q`. -/
theorem lieInner_testField_eq {T : Finset (Link ℤ)} {q : Plaq ℤ}
    (hT : ∀ f ∉ T, curlTest q f = 0) (ξ : Lie N) (B : Field ℤ (Lie N)) :
    lieInner (testField q ξ) B = ∑ f ∈ T, curlTest q f * inner ℝ (B f) ξ := by
  unfold lieInner
  rw [tsum_eq_sum (s := T) fun f hf => by simp only [testField, hT f hf, zero_smul, inner_zero_left]]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [testField, real_inner_smul_left]
  rw [real_inner_comm]

/-- `(𝒲₀A)_e·ξ = Σ_s ε_s ⟨f_{p_s,ξ}, A⟩` (13:211, 13:297). -/
theorem inner_W0_eq {e : Link ℤ}
    (hW : ∀ f, W0Kern e f =
      ((rootSteps (∑ k, (e.1 k).natAbs) e.1 e.2).map fun s => (s.2 : ℝ) * curlTest s.1 f).sum)
    (ξ : Lie N) (B : Field ℤ (Lie N)) :
    inner ℝ (∑' f, W0Kern e f • B f) ξ =
      ((rootSteps (∑ k, (e.1 k).natAbs) e.1 e.2).map fun s =>
        (s.2 : ℝ) * lieInner (testField s.1 ξ) B).sum := by
  set l := rootSteps (∑ k, (e.1 k).natAbs) e.1 e.2
  have hz : ∀ f ∉ plaqLinks l, W0Kern e f = 0 := fun f hf => by
    rw [hW]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    rw [curlTest_eq_zero_of hs hf, mul_zero]
  rw [tsum_eq_sum (s := plaqLinks l) fun f hf => by rw [hz f hf, zero_smul], sum_inner]
  have h1 : ∀ f, inner ℝ (W0Kern e f • B f) ξ =
      (l.map fun s => (s.2 : ℝ) * curlTest s.1 f * inner ℝ (B f) ξ).sum := by
    intro f
    rw [real_inner_smul_left, hW, ← List.sum_map_mul_right]
  simp only [h1]
  rw [finset_sum_list]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  rw [lieInner_testField_eq (fun f hf => curlTest_eq_zero_of hs hf), Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

/-! ## The side of `μ_m` -/

/-- `⟨Σ_s ε_s Z_{p_s}, ξ⟩` for the plaquettes of `rootDecomp`. -/
theorem inner_rootDecomp (α : ℝ) (z : Pt (Torus L)) (R : ℕ) (U : Field (Torus L) (SU N)) (y : Pt ℤ)
    (i : Dir) (ξ : Lie N) :
    inner ℝ (((rootDecomp z y i).map fun s => (s.2 : ℝ) • rootedPlaq α z R U s.1).sum) ξ =
      ((rootSteps (∑ k, (y k).natAbs) y i).map fun s =>
        (s.2 : ℝ) * inner ℝ (rootedPlaq α z R U (plaqAt z s.1)) ξ).sum := by
  rw [YMFlow.Lib.SUChart.inner_list_sum, rootDecomp, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp, real_inner_smul_left]
  rfl

theorem continuous_rootedLink (α : ℝ) (z : Pt (Torus L)) (R : ℕ) (e : Link (Torus L)) (ξ : Lie N) :
    Continuous (fun U : Field (Torus L) (SU N) => inner ℝ (rootedLink α z R U e) ξ) := by
  have h' : Continuous (fun U : Field (Torus L) (SU N) =>
      YMFlow.Lib.SUChart.skewL N (rootedField z R U e : YMFlow.Lib.SUChart.Mat N)) :=
    (YMFlow.Lib.SUChart.skewL N).continuous.comp
      (continuous_subtype_val.comp (matSmooth_rootedField z R e).continuous)
  have h2 : Continuous (fun U : Field (Torus L) (SU N) => Real.sqrt α *
      inner ℝ ξ (YMFlow.Lib.SUChart.skewL N (rootedField z R U e : YMFlow.Lib.SUChart.Mat N))) :=
    continuous_const.mul ((innerSL ℝ ξ).continuous.comp h')
  have e : (fun U : Field (Torus L) (SU N) => inner ℝ (rootedLink α z R U e) ξ) = fun U =>
      Real.sqrt α * inner ℝ ξ
        (YMFlow.Lib.SUChart.skewL N (rootedField z R U e : YMFlow.Lib.SUChart.Mat N)) := by
    funext U
    rw [rootedLink, YMFlow.Lib.SUChart.skewL_apply_Mixed, real_inner_smul_left, real_inner_comm]
  rw [e]
  exact h2

theorem continuous_rootedPlaq (α : ℝ) (z : Pt (Torus L)) (R : ℕ) (p : Plaq (Torus L)) (ξ : Lie N) :
    Continuous (fun U : Field (Torus L) (SU N) => inner ℝ (rootedPlaq α z R U p) ξ) :=
  YMFlow.Lib.Haar.IsSmooth.continuous (isSmooth_rootedPlaq α z R p ξ)

/-! ## The comparison -/

/-- `|Σ_s Σ_{s'} ε_sε_{s'}(a_{ss'} - b_{ss'})| ≤ |l||l'|ε` for signs `±1`. -/
theorem double_sum_le (l l' : List (Plaq ℤ × ℤ)) (hl : ∀ s ∈ l, s.2 = 1 ∨ s.2 = -1)
    (hl' : ∀ s ∈ l', s.2 = 1 ∨ s.2 = -1) (a b : Plaq ℤ × ℤ → Plaq ℤ × ℤ → ℝ) {ε : ℝ}
    (h : ∀ s ∈ l, ∀ s' ∈ l', |a s s' - b s s'| ≤ ε) :
    |(l.map fun s => (l'.map fun s' => (s.2 : ℝ) * s'.2 * a s s').sum).sum -
      (l.map fun s => (l'.map fun s' => (s.2 : ℝ) * s'.2 * b s s').sum).sum| ≤
      l.length * (l'.length * ε) := by
  rw [YMFlow.Lib.Misc.list_sum_sub, ← nsmul_eq_mul]
  refine (List.le_sum_of_subadditive _ abs_zero.le abs_add_le _).trans ?_
  refine (List.sum_le_card_nsmul _ (l'.length * ε) ?_).trans_eq (by simp)
  simp only [List.mem_map, exists_exists_and_eq_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro s hs
  rw [YMFlow.Lib.Misc.list_sum_sub, ← nsmul_eq_mul]
  refine (List.le_sum_of_subadditive _ abs_zero.le abs_add_le _).trans ?_
  refine (List.sum_le_card_nsmul _ ε ?_).trans_eq (by simp)
  simp only [List.mem_map, exists_exists_and_eq_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro s' hs'
  have hss : |(s.2 : ℝ) * s'.2| = 1 := by
    rcases hl s hs with h1 | h1 <;> rcases hl' s' hs' with h2 | h2 <;> simp [h1, h2]
  rw [← mul_sub, abs_mul, hss, one_mul]
  exact h s hs s' hs'

variable {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ]

/-- **Part (ii) from part (i)** (13:297): the moments of `Z_e·ξ`, `Z_{e'}·ξ'` and of `(𝒲₀A)_e·ξ`,
`(𝒲₀A)_{e'}·ξ'` differ by at most `2ρ(B + ρ) + (4R)²ε`, where `ρ` bounds (e.rootcurl) in `L³`, `B` the
variables in `L³`, and `ε` the differences of the moments of the pairs of plaquettes (part (i)). -/
theorem partII_bound {α : ℝ} {z : Pt (Torus L)} {R : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {A : Ω₀ → Field ℤ (Lie N)} {e e' : Link ℤ} {a a' : LieIdx N} (he : InBox R e) (he' : InBox R e')
    (hW : ∀ e f : Link ℤ, W0Kern e f =
      ((rootSteps (∑ k, (e.1 k).natAbs) e.1 e.2).map fun s => (s.2 : ℝ) * curlTest s.1 f).sum)
    {B ρ ε : ℝ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hX : LpLe μ 3 (fun U => inner ℝ (rootedLink α z R U (linkAt z e)) (lieBasis N a)) B)
    (hX' : LpLe μ 3 (fun U => inner ℝ (rootedLink α z R U (linkAt z e')) (lieBasis N a')) B)
    (hrc : LpLe μ 3 (fun U => ‖rootedLink α z R U (linkAt z e) -
      ((rootDecomp z e.1 e.2).map fun s => (s.2 : ℝ) • rootedPlaq α z R U s.1).sum‖) ρ)
    (hrc' : LpLe μ 3 (fun U => ‖rootedLink α z R U (linkAt z e') -
      ((rootDecomp z e'.1 e'.2).map fun s => (s.2 : ℝ) • rootedPlaq α z R U s.1).sum‖) ρ)
    (hpair : ∀ q q' : Plaq ℤ, PlaqWithin (InCube 0 R) q → PlaqWithin (InCube 0 R) q' →
      Integrable (fun U => inner ℝ (rootedPlaq α z R U (plaqAt z q)) (lieBasis N a) *
        inner ℝ (rootedPlaq α z R U (plaqAt z q')) (lieBasis N a')) μ ∧
      Integrable (fun ω => lieInner (testField q (lieBasis N a)) (A ω) *
        lieInner (testField q' (lieBasis N a')) (A ω)) P ∧
      |∫ U, inner ℝ (rootedPlaq α z R U (plaqAt z q)) (lieBasis N a) *
          inner ℝ (rootedPlaq α z R U (plaqAt z q')) (lieBasis N a') ∂μ -
        ∫ ω, lieInner (testField q (lieBasis N a)) (A ω) *
          lieInner (testField q' (lieBasis N a')) (A ω) ∂P| ≤ ε) :
    Integrable (fun U => inner ℝ (rootedLink α z R U (linkAt z e)) (lieBasis N a) *
        inner ℝ (rootedLink α z R U (linkAt z e')) (lieBasis N a')) μ ∧
    Integrable (fun ω => inner ℝ (∑' f, W0Kern e f • A ω f) (lieBasis N a) *
        inner ℝ (∑' f, W0Kern e' f • A ω f) (lieBasis N a')) P ∧
    |∫ U, inner ℝ (rootedLink α z R U (linkAt z e)) (lieBasis N a) *
          inner ℝ (rootedLink α z R U (linkAt z e')) (lieBasis N a') ∂μ -
        ∫ ω, inner ℝ (∑' f, W0Kern e f • A ω f) (lieBasis N a) *
          inner ℝ (∑' f, W0Kern e' f • A ω f) (lieBasis N a') ∂P| ≤
      2 * (ρ * (B + ρ)) + (4 * R) * ((4 * R) * ε) := by
  set l := rootSteps (∑ k, (e.1 k).natAbs) e.1 e.2
  set l' := rootSteps (∑ k, (e'.1 k).natAbs) e'.1 e'.2
  have hl := rootSteps_spec R (∑ k, (e.1 k).natAbs) e.1 e.2 he
  have hl' := rootSteps_spec R (∑ k, (e'.1 k).natAbs) e'.1 e'.2 he'
  set X := fun U => inner ℝ (rootedLink α z R U (linkAt z e)) (lieBasis N a)
  set X' := fun U => inner ℝ (rootedLink α z R U (linkAt z e')) (lieBasis N a')
  set S := fun U => (l.map fun s => (s.2 : ℝ) * inner ℝ (rootedPlaq α z R U (plaqAt z s.1)) (lieBasis N a)).sum
  set S' := fun U =>
    (l'.map fun s => (s.2 : ℝ) * inner ℝ (rootedPlaq α z R U (plaqAt z s.1)) (lieBasis N a')).sum
  have cS : Continuous S := continuous_list_sum l
    (f := fun s U => (s.2 : ℝ) * inner ℝ (rootedPlaq α z R U (plaqAt z s.1)) (lieBasis N a))
    fun s _ => continuous_const.mul (continuous_rootedPlaq _ _ _ _ _)
  have cS' : Continuous S' := continuous_list_sum l'
    (f := fun s U => (s.2 : ℝ) * inner ℝ (rootedPlaq α z R U (plaqAt z s.1)) (lieBasis N a'))
    fun s _ => continuous_const.mul (continuous_rootedPlaq _ _ _ _ _)
  have hXS : ∀ U, X U - S U = inner ℝ (rootedLink α z R U (linkAt z e) -
      ((rootDecomp z e.1 e.2).map fun s => (s.2 : ℝ) • rootedPlaq α z R U s.1).sum) (lieBasis N a) := by
    intro U
    rw [inner_sub_left, inner_rootDecomp]
  have hXS' : ∀ U, X' U - S' U = inner ℝ (rootedLink α z R U (linkAt z e') -
      ((rootDecomp z e'.1 e'.2).map fun s => (s.2 : ℝ) • rootedPlaq α z R U s.1).sum) (lieBasis N a') := by
    intro U
    rw [inner_sub_left, inner_rootDecomp]
  have hu : ∀ b : LieIdx N, ‖lieBasis N b‖ = 1 := fun b => (lieBasis N).orthonormal.1 b
  have h1 : LpLe μ 3 (fun U => X U - S U) ρ := YMFlow.Lib.Misc.lpLe_of_le hrc
    ((continuous_rootedLink _ _ _ _ _).sub cS).aestronglyMeasurable fun U => by
      rw [hXS, abs_norm]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hu, mul_one])
  have h2 : LpLe μ 3 (fun U => X' U - S' U) ρ := YMFlow.Lib.Misc.lpLe_of_le hrc'
    ((continuous_rootedLink _ _ _ _ _).sub cS').aestronglyMeasurable fun U => by
      rw [hXS', abs_norm]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hu, mul_one])
  have hS : LpLe μ 3 S (B + ρ) := by
    have e1 : S = fun U => X U - (X U - S U) := by funext U; ring
    rw [e1]
    exact lpLe_sub (by norm_num) hX h1 hB hρ
  have hmain := abs_integral_mul_sub_mul_le hρ (add_nonneg hB hρ) h1 h2
    (lpLe_mono hX' (le_add_of_nonneg_right hρ)) hS
  -- the products of the lists
  have hpl : ∀ s ∈ l, ∀ s' ∈ l', PlaqWithin (InCube 0 R) s.1 ∧ PlaqWithin (InCube 0 R) s'.1 :=
    fun s hs s' hs' => ⟨(hl s hs).1, (hl' s' hs').1⟩
  set Zp := fun (s s' : Plaq ℤ × ℤ) U => inner ℝ (rootedPlaq α z R U (plaqAt z s.1)) (lieBasis N a) *
    inner ℝ (rootedPlaq α z R U (plaqAt z s'.1)) (lieBasis N a')
  set Gp := fun (s s' : Plaq ℤ × ℤ) ω => lieInner (testField s.1 (lieBasis N a)) (A ω) *
    lieInner (testField s'.1 (lieBasis N a')) (A ω)
  have eSS : ∀ U, S U * S' U = (l.map fun s => (l'.map fun s' => (s.2 : ℝ) * s'.2 * Zp s s' U).sum).sum := by
    intro U
    rw [list_sum_mul_sum]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    congr 1
    refine List.map_congr_left fun s' _ => ?_
    simp only [Zp]
    ring
  have hYY : ∀ ω, inner ℝ (∑' f, W0Kern e f • A ω f) (lieBasis N a) *
      inner ℝ (∑' f, W0Kern e' f • A ω f) (lieBasis N a') =
        (l.map fun s => (l'.map fun s' => (s.2 : ℝ) * s'.2 * Gp s s' ω).sum).sum := by
    intro ω
    rw [inner_W0_eq (hW e), inner_W0_eq (hW e'), list_sum_mul_sum]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    congr 1
    refine List.map_congr_left fun s' _ => ?_
    simp only [Gp]
    ring
  have iZ : ∀ s ∈ l, Integrable (fun U => (l'.map fun s' => (s.2 : ℝ) * s'.2 * Zp s s' U).sum) μ :=
    fun s hs => (list_integral l' _ fun s' hs' =>
      ((hpair _ _ (hpl s hs s' hs').1 (hpl s hs s' hs').2).1.const_mul _)).1
  have iG : ∀ s ∈ l, Integrable (fun ω => (l'.map fun s' => (s.2 : ℝ) * s'.2 * Gp s s' ω).sum) P :=
    fun s hs => (list_integral l' _ fun s' hs' =>
      ((hpair _ _ (hpl s hs s' hs').1 (hpl s hs s' hs').2).2.1.const_mul _)).1
  obtain ⟨iSS, eiSS⟩ := list_integral l _ iZ
  obtain ⟨iYY, eiYY⟩ := list_integral l _ iG
  have eiSS' : ∫ U, S U * S' U ∂μ =
      (l.map fun s => (l'.map fun s' => (s.2 : ℝ) * s'.2 * ∫ U, Zp s s' U ∂μ).sum).sum := by
    simp only [eSS]
    rw [eiSS]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    rw [(list_integral l' _ fun s' hs' =>
      ((hpair _ _ (hpl s hs s' hs').1 (hpl s hs s' hs').2).1.const_mul _)).2]
    congr 1
    exact List.map_congr_left fun s' _ => integral_const_mul _ _
  have eiYY' : ∫ ω, inner ℝ (∑' f, W0Kern e f • A ω f) (lieBasis N a) *
      inner ℝ (∑' f, W0Kern e' f • A ω f) (lieBasis N a') ∂P =
      (l.map fun s => (l'.map fun s' => (s.2 : ℝ) * s'.2 * ∫ ω, Gp s s' ω ∂P).sum).sum := by
    simp only [hYY]
    rw [eiYY]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    rw [(list_integral l' _ fun s' hs' =>
      ((hpair _ _ (hpl s hs s' hs').1 (hpl s hs s' hs').2).2.1.const_mul _)).2]
    congr 1
    exact List.map_congr_left fun s' _ => integral_const_mul _ _
  have hd := double_sum_le l l' (fun s hs => (hl s hs).2) (fun s hs => (hl' s hs).2)
    (fun s s' => ∫ U, Zp s s' U ∂μ) (fun s s' => ∫ ω, Gp s s' ω ∂P) (ε := ε)
    fun s hs s' hs' => (hpair _ _ (hpl s hs s' hs').1 (hpl s hs s' hs').2).2.2
  have hlen : (l.length : ℝ) ≤ 4 * R := by
    exact_mod_cast (YMFlow.Lib.LatticeSym.length_rootSteps_le _ _ _).trans (YMFlow.Lib.LatticeSym.sum_natAbs_le he)
  have hlen' : (l'.length : ℝ) ≤ 4 * R := by
    exact_mod_cast (YMFlow.Lib.LatticeSym.length_rootSteps_le _ _ _).trans (YMFlow.Lib.LatticeSym.sum_natAbs_le he')
  refine ⟨lpLe_integrable (le_refl _) (lpLe_mul (r := 1) (lpLe_exp_mono (p := 2) (by norm_num) hX)
    (lpLe_exp_mono (p := 2) (by norm_num) hX') hB), by
      rw [show (fun ω => inner ℝ (∑' f, W0Kern e f • A ω f) (lieBasis N a) *
        inner ℝ (∑' f, W0Kern e' f • A ω f) (lieBasis N a')) = _ from funext hYY]
      exact iYY, ?_⟩
  rw [eiYY']
  rw [eiSS'] at hmain
  calc _ ≤ |∫ U, X U * X' U ∂μ -
        (l.map fun s => (l'.map fun s' => (s.2 : ℝ) * s'.2 * ∫ U, Zp s s' U ∂μ).sum).sum| +
      |(l.map fun s => (l'.map fun s' => (s.2 : ℝ) * s'.2 * ∫ U, Zp s s' U ∂μ).sum).sum -
        (l.map fun s => (l'.map fun s' => (s.2 : ℝ) * s'.2 * ∫ ω, Gp s s' ω ∂P).sum).sum| :=
        abs_sub_le _ _ _
    _ ≤ 2 * (ρ * (B + ρ)) + l.length * (l'.length * ε) := add_le_add hmain hd
    _ ≤ 2 * (ρ * (B + ρ)) + (4 * R) * ((4 * R) * ε) := by
        gcongr

end YMFlow.M456.Proofs.MovingMoments
