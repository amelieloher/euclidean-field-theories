module

public import KPZ.Defs.SHF.Polymer
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The polymer of a flow is almost surely unique (`PolymerExists.Stmt`, second part)

Source: `paper-shf/sections/07-polymer.tex:62-64` (Step 4 of the proof of Theorem E(a): "the
class `𝒜` of the bounded continuous functions of the positions at finitely many times …
determine[s] the law") (the polymer is defined by its
finite-dimensional integrals, `KPZ.SHF.IsPolymerOf`).

Two random probability measures `Pol, Pol'` on `C([a, c], ℝ²)` (`a < c`) that are polymers of
the same flow have, for every bounded continuous `ψ` of the positions at the times of a grid
from `a` to `c`, the same limit in probability, so their integrals of `ψ` agree almost surely
(`tendstoInMeasure_ae_unique`). A countable family suffices: the monomials in the functions
`X ↦ arctan (X_t)_k` at the grid times `t` (`k = 1, 2`). They separate the points of
`C([a, c], ℝ²)` (the grid times are dense), so the algebra that they span determines finite
measures on this Polish space (`ext_of_forall_mem_subalgebra_integral_eq_of_polish`, a
Stone–Weierstrass argument in Mathlib).

Main result: `KPZ.SHF.PolymerUnique.ae_eq_of_isPolymerOf`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped BoundedContinuousFunction

namespace KPZ.SHF.PolymerUnique

/-! ### The grids of times -/

/-- The grid of `M + 2` equally spaced times from `a` to `c`. -/
def gridTime (a c : ℝ) (M : ℕ) (j : Fin (M + 2)) : ℝ :=
  a + (j : ℝ) * (c - a) / (M + 1)

lemma gridTime_zero (a c : ℝ) (M : ℕ) : gridTime a c M 0 = a := by
  simp [gridTime]

lemma gridTime_last (a c : ℝ) (M : ℕ) : gridTime a c M (Fin.last (M + 1)) = c := by
  have hM : (M : ℝ) + 1 ≠ 0 := by positivity
  simp only [gridTime, Fin.val_last, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

lemma gridTime_strictMono {a c : ℝ} (hac : a < c) (M : ℕ) : StrictMono (gridTime a c M) := by
  intro i j hij
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hM : (0 : ℝ) < M + 1 := by positivity
  simp only [gridTime]
  have := mul_lt_mul_of_pos_right hij' (sub_pos.2 hac)
  linarith [div_lt_div_of_pos_right this hM]

/-- The index of the time `j/(M+1)` of the grid `M` in the grid `M L + M + L`. -/
def embL (M L : ℕ) (j : Fin (M + 2)) : Fin (M * L + M + L + 2) :=
  ⟨j * (L + 1), by
    have := j.isLt
    have h1 : (j : ℕ) ≤ M + 1 := by omega
    calc (j : ℕ) * (L + 1) ≤ (M + 1) * (L + 1) := Nat.mul_le_mul_right _ h1
      _ < M * L + M + L + 2 := by ring_nf; omega⟩

/-- The index of the time `j/(L+1)` of the grid `L` in the grid `M L + M + L`. -/
def embR (M L : ℕ) (j : Fin (L + 2)) : Fin (M * L + M + L + 2) :=
  ⟨j * (M + 1), by
    have := j.isLt
    have h1 : (j : ℕ) ≤ L + 1 := by omega
    calc (j : ℕ) * (M + 1) ≤ (L + 1) * (M + 1) := Nat.mul_le_mul_right _ h1
      _ < M * L + M + L + 2 := by ring_nf; omega⟩

lemma gridTime_embL (a c : ℝ) (M L : ℕ) (j : Fin (M + 2)) :
    gridTime a c (M * L + M + L) (embL M L j) = gridTime a c M j := by
  have hM : (M : ℝ) + 1 ≠ 0 := by positivity
  have hL : (L : ℝ) + 1 ≠ 0 := by positivity
  simp only [gridTime, embL, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

lemma gridTime_embR (a c : ℝ) (M L : ℕ) (j : Fin (L + 2)) :
    gridTime a c (M * L + M + L) (embR M L j) = gridTime a c L j := by
  have hM : (M : ℝ) + 1 ≠ 0 := by positivity
  have hL : (L : ℝ) + 1 ≠ 0 := by positivity
  simp only [gridTime, embR, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Every time of `[a, c]` is a limit of grid times. -/
lemma exists_gridTime_tendsto {a c : ℝ} (hac : a < c) {s : ℝ} (hs : s ∈ Set.Icc a c) :
    ∃ j : ∀ M : ℕ, Fin (M + 2), Tendsto (fun M => gridTime a c M (j M)) atTop (𝓝 s) := by
  have hca : 0 < c - a := sub_pos.2 hac
  have hlt : ∀ M : ℕ, ⌊(s - a) * (M + 1) / (c - a)⌋₊ < M + 2 := by
    intro M
    have hle : (s - a) * (M + 1) / (c - a) ≤ M + 1 := by
      rw [div_le_iff₀ hca]
      have : s - a ≤ c - a := by linarith [hs.2]
      nlinarith
    have := Nat.floor_le_floor hle
    have h2 : ⌊((M : ℝ) + 1)⌋₊ = M + 1 := by exact_mod_cast Nat.floor_natCast (M + 1)
    omega
  refine ⟨fun M => ⟨_, hlt M⟩, ?_⟩
  have hup : ∀ M : ℕ, gridTime a c M ⟨_, hlt M⟩ ≤ s := by
    intro M
    have hM : (0 : ℝ) < M + 1 := by positivity
    have hx : 0 ≤ (s - a) * (M + 1) / (c - a) :=
      div_nonneg (mul_nonneg (by linarith [hs.1]) hM.le) hca.le
    have hfl := Nat.floor_le hx
    simp only [gridTime]
    have : (⌊(s - a) * (M + 1) / (c - a)⌋₊ : ℝ) * (c - a) ≤ (s - a) * (M + 1) := by
      rw [le_div_iff₀ hca] at hfl
      exact hfl
    have : (⌊(s - a) * (M + 1) / (c - a)⌋₊ : ℝ) * (c - a) / (M + 1) ≤ s - a := by
      rw [div_le_iff₀ hM]
      linarith
    linarith
  have hlow : ∀ M : ℕ, s - (c - a) / (M + 1) ≤ gridTime a c M ⟨_, hlt M⟩ := by
    intro M
    have hM : (0 : ℝ) < M + 1 := by positivity
    have hfl := Nat.lt_floor_add_one ((s - a) * (M + 1) / (c - a))
    simp only [gridTime]
    have : (s - a) * (M + 1) - (c - a) ≤
        (⌊(s - a) * (M + 1) / (c - a)⌋₊ : ℝ) * (c - a) := by
      rw [div_lt_iff₀ hca] at hfl
      linarith
    have h1 : ((s - a) * (M + 1) - (c - a)) / (M + 1) ≤
        (⌊(s - a) * (M + 1) / (c - a)⌋₊ : ℝ) * (c - a) / (M + 1) :=
      div_le_div_of_nonneg_right this hM.le
    have h2 : ((s - a) * (M + 1) - (c - a)) / (M + 1) = s - a - (c - a) / (M + 1) := by
      field_simp
    linarith
  have hlim : Tendsto (fun M : ℕ => s - (c - a) / ((M : ℝ) + 1)) atTop (𝓝 s) := by
    have h0 : Tendsto (fun M : ℕ => (c - a) / ((M : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (c - a) |>.comp (tendsto_add_atTop_nat 1)
        |>.congr fun M => by simp
    simpa using (tendsto_const_nhds (x := s)).sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow hup

/-! ### Functions of the positions at grid times -/

variable {a c : ℝ} (h : a ≤ c)

/-- The positions of a path at the times of the grid `M`, as a continuous map. -/
def evalGrid (M : ℕ) : C(PathOn a c, Fin (M + 2) → Plane) :=
  ⟨fun X i => evalPath h X (gridTime a c M i), by
    refine continuous_pi fun i => ?_
    exact continuous_eval_const (Set.projIcc a c h (gridTime a c M i))⟩

/-- `g` is a bounded continuous function of the positions of the path at the times of some
grid. -/
def IsGridFun (g : PathOn a c → ℝ) : Prop :=
  ∃ (M : ℕ) (ψ : (Fin (M + 2) → Plane) →ᵇ ℝ), ∀ X, g X = ψ (evalGrid h M X)

lemma isGridFun_one : IsGridFun h (1 : PathOn a c → ℝ) :=
  ⟨0, BoundedContinuousFunction.const _ 1, fun _ => rfl⟩

lemma IsGridFun.mul {g g' : PathOn a c → ℝ} (hg : IsGridFun h g) (hg' : IsGridFun h g') :
    IsGridFun h (g * g') := by
  obtain ⟨M, ψ, hψ⟩ := hg
  obtain ⟨L, ψ', hψ'⟩ := hg'
  refine ⟨M * L + M + L,
    ψ.compContinuous ⟨fun x i => x (embL M L i), by fun_prop⟩ *
      ψ'.compContinuous ⟨fun x i => x (embR M L i), by fun_prop⟩, fun X => ?_⟩
  simp only [Pi.mul_apply, hψ, hψ', BoundedContinuousFunction.coe_mul,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
  simp only [evalGrid, ContinuousMap.coe_mk, gridTime_embL, gridTime_embR]

/-! ### The generators -/

/-- `arctan` as a bounded continuous function. -/
def arctanB : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨Real.arctan, Real.continuous_arctan⟩ Real.pi
    fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]
      constructor <;>
      linarith [Real.arctan_lt_pi_div_two x, Real.neg_pi_div_two_lt_arctan x,
        Real.arctan_lt_pi_div_two y, Real.neg_pi_div_two_lt_arctan y]

/-- The index set of the generators: a grid `M`, a time `j` of it, a coordinate `k`. -/
abbrev Gen := (M : ℕ) × Fin (M + 2) × Fin 2

/-- The bounded continuous function `x ↦ arctan (x_j)_k` of the positions at the grid `M`. -/
def coordB (M : ℕ) (j : Fin (M + 2)) (k : Fin 2) : (Fin (M + 2) → Plane) →ᵇ ℝ :=
  arctanB.compContinuous ⟨fun x => x j k, by fun_prop⟩

/-- The generator `X ↦ arctan (X_t)_k` at the time `t` of index `j` of the grid `M`. -/
def gen (g : Gen) : PathOn a c →ᵇ ℝ :=
  (coordB g.1 g.2.1 g.2.2).compContinuous (evalGrid h g.1)

/-- The monomial of a list of generators. -/
def mono (l : List Gen) : PathOn a c →ᵇ ℝ :=
  (l.map (gen h)).prod

lemma isGridFun_gen (g : Gen) : IsGridFun h (gen h g : PathOn a c → ℝ) :=
  ⟨g.1, coordB g.1 g.2.1 g.2.2, fun _ => rfl⟩

lemma isGridFun_mono (l : List Gen) : IsGridFun h (mono h l : PathOn a c → ℝ) := by
  induction l with
  | nil => simpa [mono] using isGridFun_one h
  | cons g l ih =>
    simp only [mono, List.map_cons, List.prod_cons, BoundedContinuousFunction.coe_mul] at ih ⊢
    exact (isGridFun_gen h g).mul h ih

/-- The generators separate the points of `C([a, c], ℝ²)`. -/
lemma exists_gen_ne (hac : a < c) {X Y : PathOn a c} (hXY : X ≠ Y) :
    ∃ g : Gen, gen h g X ≠ gen h g Y := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  apply hXY
  have hgrid : ∀ (M : ℕ) (j : Fin (M + 2)),
      evalPath h X (gridTime a c M j) = evalPath h Y (gridTime a c M j) := by
    intro M j
    ext k
    exact Real.arctan_injective (hcon ⟨M, j, k⟩)
  ext1 s
  obtain ⟨j, hj⟩ := exists_gridTime_tendsto hac s.2
  have hcont : ∀ Z : PathOn a c,
      Tendsto (fun M => evalPath h Z (gridTime a c M (j M))) atTop (𝓝 (Z s)) := by
    intro Z
    have := ((Z.continuous.comp (continuous_projIcc (a := a) (b := c) (h := h))).tendsto
      (s : ℝ)).comp hj
    simpa [evalPath, Function.comp_def, Set.projIcc_val] using this
  exact tendsto_nhds_unique ((hcont X).congr fun M => hgrid M (j M)) (hcont Y)

/-! ### The algebra of the generators -/

/-- The algebra spanned by the generators; it is closed under `star` (the identity on `ℝ`). -/
def genAlgebra : StarSubalgebra ℝ (PathOn a c →ᵇ ℝ) where
  toSubalgebra := Algebra.adjoin ℝ (Set.range (gen h))
  star_mem' {f} hf := by
    have : star f = f := by
      ext x
      simp
    rwa [this]

lemma separatesPoints_genAlgebra (hac : a < c) :
    ((genAlgebra h).map (toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro X Y hXY
  obtain ⟨g, hg⟩ := exists_gen_ne h hac hXY
  refine ⟨gen h g, ?_, hg⟩
  simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
    SetLike.mem_coe, exists_exists_and_eq_and]
  exact ⟨gen h g, Algebra.subset_adjoin ⟨g, rfl⟩, rfl⟩

lemma exists_mono_of_mem_closure {f : PathOn a c →ᵇ ℝ}
    (hf : f ∈ Submonoid.closure (Set.range (gen h))) : ∃ l : List Gen, f = mono h l := by
  induction hf using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact ⟨[g], by simp [mono]⟩
  | one => exact ⟨[], by simp [mono]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨l', rfl⟩ := hy
    exact ⟨l ++ l', by simp [mono]⟩

/-- Two finite measures with the same integrals of all monomials are equal. -/
lemma eq_of_forall_mono (hac : a < c) {μ ν : Measure (PathOn a c)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : ∀ l : List Gen, ∫ X, mono h l X ∂μ = ∫ X, mono h l X ∂ν) :
    μ = ν := by
  have key : ∀ f ∈ Submodule.span ℝ
      (Submonoid.closure (Set.range (gen h)) : Set (PathOn a c →ᵇ ℝ)),
      ∫ X, f X ∂μ = ∫ X, f X ∂ν := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := exists_mono_of_mem_closure h hx
      exact hμν l
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [integral_add (x.integrable μ) (y.integrable μ),
        integral_add (x.integrable ν) (y.integrable ν), hx, hy]
    | smul r x _ hx =>
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, hx]
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ)
    (separatesPoints_genAlgebra h hac) fun f hf => key f ?_
  have hf' : f ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ (Set.range (gen h))) := hf
  rwa [Algebra.adjoin_eq_span] at hf'

/-! ### Uniqueness -/

/-- **The polymer of a flow is almost surely unique.** Two polymers `Pol, Pol'` of the same flow
on `C([b, T - b], ℝ²)`, `b < T - b`, are almost surely equal. -/
theorem ae_eq_of_isPolymerOf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Flow Ω}
    {b T : ℝ} (h : b ≤ T - b) (hbT : b < T - b)
    {Pol Pol' : Ω → ProbabilityMeasure (PathOn b (T - b))}
    (hPol : IsPolymerOf P Z b T h Pol) (hPol' : IsPolymerOf P Z b T h Pol') :
    Pol =ᵐ[P] Pol' := by
  have hmono : ∀ l : List Gen, ∀ᵐ ω ∂P,
      ∫ X, mono h l X ∂(Pol ω : Measure (PathOn b (T - b))) =
        ∫ X, mono h l X ∂(Pol' ω : Measure (PathOn b (T - b))) := by
    intro l
    obtain ⟨M, ψ, hψ⟩ := isGridFun_mono h l
    have h1 := hPol.2 M (gridTime b (T - b) M) (gridTime_strictMono hbT M)
      (gridTime_zero _ _ _) (gridTime_last _ _ _) ψ
    have h2 := hPol'.2 M (gridTime b (T - b) M) (gridTime_strictMono hbT M)
      (gridTime_zero _ _ _) (gridTime_last _ _ _) ψ
    filter_upwards [tendstoInMeasure_ae_unique h1 h2] with ω hω
    simp only [hψ]
    exact hω
  rw [← ae_all_iff] at hmono
  filter_upwards [hmono] with ω hω
  have := (Pol ω).2
  have := (Pol' ω).2
  exact Subtype.ext (eq_of_forall_mono h hbT hω)

end KPZ.SHF.PolymerUnique
