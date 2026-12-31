module

public import SigmaModel.Statements.Bg.Oper.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Order.CompleteLattice.Finset

/-!
# The gap from a dense span of scalar eigenfunctions

The weak Laplacian relation is symmetric by the gradient form at L219–L226.
A triangular family of tests gives an eigenfunction span, and its positive eigenvalues
give the form bound used at L4741.
-/

@[expose] public section

open Set Finset
open scoped InnerProductSpace

namespace SigmaModel.Bg.FiniteGap

variable {𝕜 E F : Type} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The weak Laplacian relation of a gradient graph. -/
def lapPair (G : Submodule 𝕜 (WithLp 2 (E × F))) (x y : E) : Prop :=
  ∃ u : F, WithLp.toLp 2 (x, u) ∈ G ∧ GraphAdjoint G u y

variable {G : Submodule 𝕜 (WithLp 2 (E × F))}

private theorem adj_add {u v : F} {x y : E} (hu : GraphAdjoint G u x)
    (hv : GraphAdjoint G v y) : GraphAdjoint G (u + v) (x + y) := by
  intro w hw
  rw [inner_add_left, inner_add_left, hu w hw, hv w hw]

private theorem adj_smul {u : F} {x : E} (hu : GraphAdjoint G u x) (a : 𝕜) :
    GraphAdjoint G (a • u) (a • x) := by
  intro w hw
  rw [inner_smul_left, inner_smul_left, hu w hw]

theorem lapPair.add {x y x' y' : E} (hx : lapPair G x y) (hx' : lapPair G x' y') :
    lapPair G (x + x') (y + y') := by
  obtain ⟨u, hu, ha⟩ := hx
  obtain ⟨v, hv, hb⟩ := hx'
  exact ⟨u + v, G.add_mem hu hv, adj_add ha hb⟩

theorem lapPair.smul {x y : E} (hx : lapPair G x y) (a : 𝕜) :
    lapPair G (a • x) (a • y) := by
  obtain ⟨u, hu, ha⟩ := hx
  exact ⟨a • u, G.smul_mem a hu, adj_smul ha a⟩

private theorem lap_sub {x y x' y' : E} (hx : lapPair G x y) (hx' : lapPair G x' y') :
    lapPair G (x - x') (y - y') := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hx.add (hx'.smul (-1 : 𝕜))

private theorem lap_zero : lapPair G (0 : E) 0 :=
  ⟨0, G.zero_mem, by intro w hw; simp⟩

private theorem lap_symm {x y x' y' : E} (hx : lapPair G x y) (hx' : lapPair G x' y') :
    ⟪y, x'⟫_𝕜 = ⟪x, y'⟫_𝕜 := by
  obtain ⟨u, hu, ha⟩ := hx
  obtain ⟨v, hv, hb⟩ := hx'
  have h := ha _ hv
  change ⟪y, x'⟫_𝕜 = ⟪u, v⟫_𝕜 at h
  have h' := hb _ hu
  change ⟪y', x⟫_𝕜 = ⟪v, u⟫_𝕜 at h'
  rw [h]
  simpa only [inner_conj_symm] using congrArg (starRingEnd 𝕜) h'.symm

/-- Eigenspace with real eigenvalue for the weak relation. -/
def lapEigenspace (G : Submodule 𝕜 (WithLp 2 (E × F))) (l : ℝ) : Submodule 𝕜 E where
  carrier := {x | lapPair G x ((l : 𝕜) • x)}
  zero_mem' := by
    change lapPair G (0 : E) ((l : 𝕜) • (0 : E))
    rw [smul_zero]
    exact lap_zero
  add_mem' := by
    intro x y hx hy
    change lapPair G (x + y) ((l : 𝕜) • (x + y))
    rw [smul_add]
    exact lapPair.add hx hy
  smul_mem' a x hx := by
    change lapPair G (a • x) ((l : 𝕜) • (a • x))
    rw [smul_comm (l : 𝕜) a x]
    exact lapPair.smul hx a

private theorem eigen_orthogonal {a b : ℝ} (hab : a ≠ b) {x y : E}
    (hx : x ∈ lapEigenspace G a) (hy : y ∈ lapEigenspace G b) : ⟪x, y⟫_𝕜 = 0 := by
  have h := lap_symm (G := G) (show lapPair G x ((a : 𝕜) • x) from hx)
    (show lapPair G y ((b : 𝕜) • y) from hy)
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_ofReal] at h
  exact (mul_eq_zero.mp (show ((a : 𝕜) - (b : 𝕜)) * ⟪x, y⟫_𝕜 = 0 by
    rw [sub_mul, h, sub_self])).resolve_left
      (sub_ne_zero.mpr (fun h => hab (RCLike.ofReal_injective h)))

/-- The constants and the span of all eigenspaces at or above the proposed gap. -/
def testSpan (G : Submodule 𝕜 (WithLp 2 (E × F))) (one : E) (d : ℝ) : Submodule 𝕜 E :=
  (𝕜 ∙ one) ⊔ ⨆ l : {a : ℝ // d ≤ a}, lapEigenspace G l

private def shiftedImage (G : Submodule 𝕜 (WithLp 2 (E × F))) (K : Submodule 𝕜 E)
    (l : ℝ) : Submodule 𝕜 E where
  carrier := {y | ∃ x ∈ K, lapPair G x ((l : 𝕜) • x + y)}
  zero_mem' := ⟨0, K.zero_mem, by simpa using (lap_zero (G := G))⟩
  add_mem' := by
    rintro y z ⟨x, hx, hxy⟩ ⟨w, hw, hwz⟩
    refine ⟨x + w, K.add_mem hx hw, ?_⟩
    rw [smul_add, add_add_add_comm]
    exact hxy.add hwz
  smul_mem' := by
    rintro a y ⟨x, hx, hxy⟩
    refine ⟨a • x, K.smul_mem a hx, ?_⟩
    rw [← smul_comm, ← smul_add]
    exact hxy.smul a

private theorem eigen_split {K : Submodule 𝕜 E} {a b : ℝ}
    (ha : lapEigenspace G a ≤ K) :
    lapEigenspace G a ≤ lapEigenspace G b ⊔ shiftedImage G K b := by
  intro x hx
  by_cases he : a = b
  · exact Submodule.mem_sup.mpr ⟨x, he ▸ hx, 0, Submodule.zero_mem _, add_zero x⟩
  · refine Submodule.mem_sup.mpr ⟨0, Submodule.zero_mem _, x, ?_, zero_add x⟩
    let c : 𝕜 := ((a : 𝕜) - (b : 𝕜))⁻¹
    refine ⟨c • x, K.smul_mem c (ha hx), ?_⟩
    have hc : ((a : 𝕜) - (b : 𝕜)) * c = 1 :=
      mul_inv_cancel₀ (sub_ne_zero.mpr fun h => he (RCLike.ofReal_injective h))
    have hh : (b : 𝕜) * c + 1 = c * (a : 𝕜) := by
      rw [sub_mul] at hc
      linear_combination -hc
    have hscale : (b : 𝕜) • (c • x) + x = c • ((a : 𝕜) • x) := by
      calc
        _ = ((b : 𝕜) * c + 1) • x := by rw [add_smul, smul_smul, one_smul]
        _ = _ := by rw [hh, smul_smul]
    rw [hscale]
    exact lapPair.smul hx c

/-- A triangular test belongs to the eigenfunction span when its remainder already does. -/
theorem mem_testSpan_of_remainder {d l : ℝ} {one x y : E}
    (h₀ : lapPair G one 0) (hl : d ≤ l) (hy : y ∈ testSpan G one d)
    (hx : lapPair G x ((l : 𝕜) • x + y)) : x ∈ testSpan G one d := by
  let K := testSpan G one d
  have hzero : 𝕜 ∙ one ≤ lapEigenspace G 0 :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (by simpa [lapEigenspace] using h₀)
  have he (a : {a : ℝ // d ≤ a}) : lapEigenspace G a ≤ K :=
    (le_iSup (fun b : {a : ℝ // d ≤ a} => lapEigenspace G b) a).trans le_sup_right
  have hz : K ≤ lapEigenspace G l ⊔ shiftedImage G K l := by
    apply sup_le
    · rw [Submodule.span_singleton_le_iff_mem]
      by_cases hl₀ : l = 0
      · exact Submodule.mem_sup.mpr ⟨one, hl₀ ▸ hzero (Submodule.mem_span_singleton_self one),
          0, Submodule.zero_mem _, add_zero one⟩
      · refine Submodule.mem_sup.mpr ⟨0, Submodule.zero_mem _, one, ?_, zero_add one⟩
        let c : 𝕜 := -(l : 𝕜)⁻¹
        refine ⟨c • one, K.smul_mem c (Submodule.mem_sup.mpr
          ⟨one, Submodule.mem_span_singleton_self _, 0, Submodule.zero_mem _, add_zero _⟩), ?_⟩
        have hc : (l : 𝕜) * c = -1 := by
          dsimp [c]
          rw [mul_neg, mul_inv_cancel₀ (fun h => hl₀ (RCLike.ofReal_eq_zero.mp h))]
        rw [smul_smul, hc, neg_one_smul, neg_add_cancel]
        simpa only [smul_zero] using h₀.smul c
    · exact iSup_le (fun a => eigen_split (he a))
  obtain ⟨z, hz, t, ht, hzt⟩ := Submodule.mem_sup.mp (hz hy)
  obtain ⟨w, hw, hwt⟩ := ht
  have hh : lapPair G (x - w) ((l : 𝕜) • (x - w) + z) := by
    convert lap_sub hx hwt using 1
    rw [← hzt, smul_sub]
    abel
  have hz' : lapPair G z ((l : 𝕜) • z) := hz
  have hz0 : z = 0 := by
    have h := lap_symm hh hz'
    simp only [inner_add_left, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
      add_eq_left] at h
    exact inner_self_eq_zero.mp h
  have hxw : x - w ∈ lapEigenspace G l := by
    change lapPair G (x - w) ((l : 𝕜) • (x - w))
    simpa only [hz0, add_zero] using hh
  simpa only [sub_add_cancel] using K.add_mem (he ⟨l, hl⟩ hxw) hw

private theorem eigen_primitive {d l : ℝ} (hd : 0 < d) (hl : d ≤ l)
    {x : E} (hx : x ∈ lapEigenspace G l) :
    ∃ t : F, GraphAdjoint G t x ∧ ‖t‖ ^ 2 ≤ ‖x‖ ^ 2 / d ∧
      ∃ u, WithLp.toLp 2 (x, u) ∈ G ∧ t = (↑l⁻¹ : 𝕜) • u := by
  obtain ⟨u, hu, ha⟩ : lapPair G x ((l : 𝕜) • x) := hx
  have hl₀ : 0 < l := hd.trans_le hl
  have h := ha _ hu
  change ⟪(l : 𝕜) • x, x⟫_𝕜 = ⟪u, u⟫_𝕜 at h
  have hu' : ‖u‖ ^ 2 = l * ‖x‖ ^ 2 := by
    simpa only [inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
      inner_self_eq_norm_sq] using (congrArg RCLike.re h).symm
  refine ⟨(↑l⁻¹ : 𝕜) • u, ?_, ?_, u, hu, rfl⟩
  · simpa only [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hl₀.ne',
      RCLike.ofReal_one, one_smul] using adj_smul ha (↑l⁻¹ : 𝕜)
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hl₀.le), mul_pow, hu']
    rw [show l⁻¹ ^ 2 * (l * ‖x‖ ^ 2) = ‖x‖ ^ 2 / l by field_simp]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hd hl

private theorem orthogonal_eigen_of_mem_iSup {d : ℝ}
    (s : Finset {a : ℝ // d ≤ a}) {l : {a : ℝ // d ≤ a}} (hl : l ∉ s)
    {y z : E} (hy : y ∈ lapEigenspace G l) (hz : z ∈ ⨆ a ∈ s, lapEigenspace G a) :
    ⟪z, y⟫_𝕜 = 0 := by
  have hle : (⨆ a ∈ s, lapEigenspace G a) ≤ (𝕜 ∙ y)ᗮ := by
    refine iSup_le fun a => iSup_le fun ha => ?_
    intro w hw
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro v hv
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hne : (a : ℝ) ≠ l := fun h => hl (Subtype.ext h ▸ ha)
    rw [inner_smul_right, eigen_orthogonal hne hw hy, mul_zero]
  exact (Submodule.mem_orthogonal' _ _).mp (hle hz) y (Submodule.mem_span_singleton_self y)

private theorem finite_span_primitive {d : ℝ} (hd : 0 < d)
    (s : Finset {a : ℝ // d ≤ a}) {x : E}
    (hx : x ∈ ⨆ l ∈ s, lapEigenspace G l) :
    ∃ t : F, GraphAdjoint G t x ∧ ‖t‖ ^ 2 ≤ ‖x‖ ^ 2 / d := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have hx' : x = 0 := by simpa using hx
    subst x
    exact ⟨0, by intro w hw; simp, by simp⟩
  | insert l s hl ih =>
    rw [Finset.iSup_insert] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨v, hv, hvn, u, hu, rfl⟩ := eigen_primitive hd l.property hy
    obtain ⟨t, ht, htn⟩ := ih hz
    have hzy := orthogonal_eigen_of_mem_iSup s hl hy hz
    have ht₀ := ht _ hu
    change ⟪z, y⟫_𝕜 = ⟪t, u⟫_𝕜 at ht₀
    have huv : ⟪(↑(l : ℝ)⁻¹ : 𝕜) • u, t⟫_𝕜 = 0 := by
      rw [inner_smul_left, ← inner_conj_symm u t, ← ht₀, hzy, map_zero, mul_zero]
    have hyz : ⟪y, z⟫_𝕜 = 0 := by rw [← inner_conj_symm y z, hzy, map_zero]
    have hP := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ huv
    have hQ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hyz
    simp only [← pow_two] at hP hQ
    refine ⟨_ + t, adj_add hv ht, ?_⟩
    rw [hP, hQ, add_div]
    exact add_le_add hvn htn

private theorem span_orthogonal_const {one x : E} {d : ℝ} (hd : 0 < d)
    (h₀ : lapPair G one 0) (hx : x ∈ ⨆ l : {a : ℝ // d ≤ a}, lapEigenspace G l) :
    ⟪x, one⟫_𝕜 = 0 := by
  have hzero : one ∈ lapEigenspace G 0 := by simpa [lapEigenspace] using h₀
  have hle : (⨆ l : {a : ℝ // d ≤ a}, lapEigenspace G l) ≤ (𝕜 ∙ one)ᗮ := by
    refine iSup_le fun a => ?_
    intro y hy
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro v hv
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [inner_smul_right, eigen_orthogonal (hd.trans_le a.property).ne' hy hzero, mul_zero]
  exact (Submodule.mem_orthogonal' _ _).mp (hle hx) one (Submodule.mem_span_singleton_self one)

/-- A dense set of eigenfunctions gives the gap on the closed gradient graph. -/
theorem gap_of_dense_testSpan {one : E} {d : ℝ} (hd : 0 < d)
    (h₀ : lapPair G one 0) (hD : Dense (testSpan G one d : Set E))
    {f : E} {T : F} (hG : WithLp.toLp 2 (f, T) ∈ G) (hf : ⟪one, f⟫_𝕜 = 0) :
    d * ‖f‖ ^ 2 ≤ ‖T‖ ^ 2 := by
  classical
  have hle : ∀ y ∈ (testSpan G one d : Set E),
      ‖⟪y, f⟫_𝕜‖ ^ 2 ≤ (‖y‖ ^ 2 / d) * ‖T‖ ^ 2 := by
    intro y hy
    obtain ⟨c, hc, x, hx, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc
    obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hx
    obtain ⟨t, ht, htn⟩ := finite_span_primitive hd s hs
    have ho := span_orthogonal_const hd h₀ hx
    have he : ⟪a • one, x⟫_𝕜 = 0 := by
      rw [inner_smul_left, ← inner_conj_symm one x, ho, map_zero, mul_zero]
    have hP := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ he
    simp only [← pow_two] at hP
    have hax : ‖x‖ ^ 2 ≤ ‖a • one + x‖ ^ 2 := by
      rw [hP]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hip := ht _ hG
    change ⟪x, f⟫_𝕜 = ⟪t, T⟫_𝕜 at hip
    rw [inner_add_left, inner_smul_left, hf, mul_zero, zero_add, hip]
    calc
      _ ≤ (‖t‖ * ‖T‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (htn.trans (div_le_div_of_nonneg_right hax hd.le)) (sq_nonneg _)
  have hclosed : IsClosed {y : E | ‖⟪y, f⟫_𝕜‖ ^ 2 ≤ (‖y‖ ^ 2 / d) * ‖T‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hff := closure_minimal hle hclosed (hD f)
  change ‖⟪f, f⟫_𝕜‖ ^ 2 ≤ (‖f‖ ^ 2 / d) * ‖T‖ ^ 2 at hff
  by_cases he : f = 0
  · simp [he]
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg f)] at hff
  have hp : 0 < ‖f‖ ^ 2 / d := div_pos (sq_pos_of_pos (norm_pos_iff.mpr he)) hd
  apply le_of_mul_le_mul_left _ hp
  rw [show ‖f‖ ^ 2 / d * (d * ‖f‖ ^ 2) = (‖f‖ ^ 2) ^ 2 by field_simp]
  exact hff

end SigmaModel.Bg.FiniteGap


