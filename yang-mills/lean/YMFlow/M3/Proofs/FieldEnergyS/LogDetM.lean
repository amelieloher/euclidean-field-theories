module

public import YMFlow.M3.Proofs.FieldEnergyS.DLoc
public import YMFlow.Paper.Defs.AppBGraph2
public import YMFlow.Lib.Taylor.RY1
public import YMFlow.Lib.Laplace.RY1

/-!
# l.fieldenergy, Part B: the vertices of `-log|det(𝔨_*𝒟(A))|` of the orders one and two on a torus (B:313)

With `M(A) = 𝔨_U𝒟_U(A)`, `R(A) = (𝔨_U𝒟_U(0))⁻¹M(A)`: `M(A) = M(0)R(A)`, so `det(MᵀM) = det(R)² det(M(0)ᵀM(0))` (`negLogDet_eq`),
and the derivatives at `A = 0` are traces (`logdet_vertex_one`, `logdet_vertex_two`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {L : ℕ+} {TT : Type}

theorem sum_IG {b : ℕ} (f : GLabT L N → ℝ) (hf : ∀ φ, InCoarseT b φ.1 → f φ = 0) : ∑ φ : Lib.Laplace.IntLab b L N, f φ.1 = ∑ φ, f φ := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun φ : GLabT L N => ¬ InCoarseT b φ.1) (by simp) f]
  refine Finset.sum_filter_of_ne fun φ _ h h' => h (hf φ h')

theorem tsum_comp_sub {P : TT → Prop} [Fintype {τ // P τ}] (f : TT → ℝ) :
    ∑' τ, (if P τ then f τ else 0) = ∑ τ : {τ // P τ}, f τ.1 := by
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  have e := tsum_subtype {τ : TT | P τ} f
  refine Eq.trans (tsum_congr fun τ => ?_) e.symm
  simp [Set.indicator]

section Matrices

variable (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT) (b : ℕ) (U : Field (Torus L) (SU N))

/-- `𝔨_U𝒟_U(A)`. -/
def mM (A : Field (Torus L) (Lie N)) : Matrix {τ // tg.comp τ} (Lib.Laplace.IntLab b L N) ℝ := fun τ φ =>
  ∑ i, G.k U τ.1 i * gaugeDKer U A i φ.1

/-- `(𝔨_U𝒟_U(0))⁻¹`. -/
def mI : Matrix (Lib.Laplace.IntLab b L N) {τ // tg.comp τ} ℝ := fun φ τ => G.inv U φ.1 τ.1

/-- `𝒩𝒟_U(A)`. -/
def mR (A : Field (Torus L) (Lie N)) : Matrix (Lib.Laplace.IntLab b L N) (Lib.Laplace.IntLab b L N) ℝ := fun φ φ' =>
  ∑ i, gaugeNT tg G b U φ.1 i * gaugeDKer U A i φ'.1

variable {tg G b U} [Fintype {τ // tg.comp τ}] {δ c : ℝ} {C : ℕ → ℝ}

theorem mR_eq (A : Field (Torus L) (Lie N)) : mR tg G b U A = mI tg G b U * mM tg G b U A := by
  ext φ φ'
  have h1 : ∀ i, gaugeNT tg G b U φ.1 i = ∑ τ : {τ // tg.comp τ}, G.inv U φ.1 τ.1 * G.k U τ.1 i := fun i => by
    unfold gaugeNT
    rw [if_neg φ.2]
    exact tsum_comp_sub (P := tg.comp) fun τ => G.inv U φ.1 τ * G.k U τ i
  simp only [mR, Matrix.mul_apply, mI, mM, h1, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun i _ => by ring

variable (hG : IsGaugeCondOn (InCoarseT b (L := L)) tg δ c C G) (hU : ∀ p, absSU (hol U p) ≤ δ)
include hG hU

theorem mI_mM : mI tg G b U * mM tg G b U 0 = 1 := by
  ext φ φ'
  have h := (hG U hU).1 φ.1 φ'.1 φ.2 φ'.2
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [tsum_fintype] at h
  rw [tsum_comp_sub (P := tg.comp) fun τ => G.inv U φ.1 τ * ∑ i, G.k U τ i * gaugeDKer U 0 i φ'.1] at h
  refine h.trans ?_
  by_cases h' : φ = φ'
  · rw [if_pos h', if_pos (congrArg _ h')]
  · rw [if_neg h', if_neg fun h'' => h' (Subtype.ext h'')]

omit [Fintype {τ // tg.comp τ}] in
theorem mM_mI : mM tg G b U 0 * mI tg G b U = 1 := by
  ext τ τ'
  have h := (hG U hU).2.1 τ.1 τ'.1 τ.2 τ'.2
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [tsum_fintype] at h
  rw [← sum_IG (b := b) _ fun φ hφ => if_pos hφ] at h
  refine Eq.trans (Finset.sum_congr rfl fun φ _ => ?_) (h.trans ?_)
  · rw [if_neg φ.2]; rfl
  · by_cases h' : τ = τ'
    · rw [if_pos h', if_pos (congrArg _ h')]
    · rw [if_neg h', if_neg fun h'' => h' (Subtype.ext h'')]

theorem mR_zero : mR tg G b U 0 = 1 := by rw [mR_eq, mI_mM hG hU]

theorem mM_eq (A : Field (Torus L) (Lie N)) : mM tg G b U A = mM tg G b U 0 * mR tg G b U A := by
  rw [mR_eq, ← Matrix.mul_assoc, mM_mI hG hU, Matrix.one_mul]

omit hG hU in
theorem gram_eq (A : Field (Torus L) (Lie N)) :
    gaugeGramT tg G b U A = ((mM tg G b U A).transpose * mM tg G b U A).det := by
  unfold gaugeGramT
  congr 1
  ext φ φ'
  rw [Matrix.mul_apply]
  exact tsum_comp_sub (P := tg.comp) fun τ =>
    (∑ i, G.k U τ i * gaugeDKer U A i φ.1) * (∑ i, G.k U τ i * gaugeDKer U A i φ'.1)

/-- **The vertex function of `-log|det|`** where `det R ≠ 0`. -/
theorem negLogDet_eq (A : Field (Torus L) (Lie N)) (hA : (mR tg G b U A).det ≠ 0) :
    negLogDetT tg G b U A = -Real.log (mR tg G b U A).det +
      -(Real.log ((mM tg G b U 0).transpose * mM tg G b U 0).det / 2) := by
  set M₀ := mM tg G b U 0
  set R := mR tg G b U A
  have h1 : (M₀.transpose * M₀).det ≠ 0 := by
    have h2 : M₀.transpose * M₀ * (mI tg G b U * (mI tg G b U).transpose) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc M₀, mM_mI hG hU, Matrix.one_mul, ← Matrix.transpose_mul, mI_mM hG hU,
        Matrix.transpose_one]
    intro h0
    have h3 := congrArg Matrix.det h2
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h3
    exact zero_ne_one h3
  have h4 : gaugeGramT tg G b U A = R.det ^ 2 * (M₀.transpose * M₀).det := by
    rw [gram_eq, mM_eq hG hU A, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M₀.transpose, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose]
    ring
  unfold negLogDetT
  rw [h4, Real.log_mul (pow_ne_zero 2 hA) h1, Real.log_pow]
  push_cast; ring

end Matrices

/-! ## The derivatives -/

/-- `𝒟_{exp B}(A)` at one entry. -/
theorem dker_gK {R : Type} [CommRing R] (i : Link R × LieIdx N) (φ : Pt R × LieIdx N) : ∃ u v : Lie N,
    ∀ B A : Field R (Lie N), gaugeDKer (expField B) A i φ = gK u v (lieBasis N i.2) (A i.1, B i.1) :=
  ⟨_, _, fun _ _ => rfl⟩

theorem dker_smooth_A (B : Field (Torus L) (Lie N)) (i : FLabT L N) (φ : GLabT L N) (n : ℕ) :
    ContDiffAt ℝ n (fun A : Field (Torus L) (Lie N) => gaugeDKer (expField B) A i φ) 0 := by
  obtain ⟨u, v, h⟩ := dker_gK i φ
  simp only [h]
  refine ContDiffAt.comp (g := gK u v (lieBasis N i.2)) (0 : Field (Torus L) (Lie N))
    (contDiffAt_gK_at u v _ (B i.1) n) (ContDiffAt.prodMk ?_ contDiffAt_const)
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) i.1).contDiff.contDiffAt

section Derivatives

variable (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT) (b : ℕ) (B : Field (Torus L) (Lie N))

/-- `𝒟_B𝒩`, the kernels of the traces, on the field labels. -/
def QT {n : ℕ} (is : Fin n → FLabT L N) (j j' : FLabT L N) : ℝ :=
  ∑ φ, gDer is j φ B * gaugeNT tg G b (expField B) φ j'

theorem mR_smooth (φ φ' : Lib.Laplace.IntLab b L N) (n : ℕ) : ContDiffAt ℝ n (fun A => mR tg G b (expField B) A φ φ') 0 :=
  ContDiffAt.sum fun i _ => contDiffAt_const.mul (dker_smooth_A B i φ'.1 n)

theorem mR_deriv {n : ℕ} (is : Fin n → FLabT L N) (φ φ' : Lib.Laplace.IntLab b L N) :
    iteratedFDeriv ℝ n (fun A => mR tg G b (expField B) A φ φ') 0 (fun r => atLink (YMFlow.Lib.Critical.lk is r) (YMFlow.Lib.Critical.bs is r)) =
      ∑ i, gaugeNT tg G b (expField B) φ.1 i * gDer is i φ'.1 B := by
  have h1 : ∀ i ∈ Finset.univ, ContDiffAt ℝ n (fun A : Field (Torus L) (Lie N) =>
      gaugeNT tg G b (expField B) φ.1 i * gaugeDKer (expField B) A i φ'.1) 0 := fun i _ =>
    contDiffAt_const.mul (dker_smooth_A B i φ'.1 n)
  unfold mR
  rw [iteratedFDeriv_fun_sum_apply h1, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := gaugeNT tg G b (expField B) φ.1 i)
    (dker_smooth_A B i φ'.1 n)
  simp only [smul_eq_mul] at h2
  rw [h2, _root_.smul_apply, smul_eq_mul, ← YMFlow.Lib.Critical.dirDeriv_eq_iter (dker_smooth_A B i φ'.1 n)]
  rfl

variable {tg G b B} [Fintype {τ // tg.comp τ}] {δ c : ℝ} {C : ℕ → ℝ}
  (hG : IsGaugeCondOn (InCoarseT b (L := L)) tg δ c C G) (hU : ∀ p, absSU (hol (expField B) p) ≤ δ)
include hG hU

/-- The vertex in terms of `log det R`. -/
theorem logdet_dir {n : ℕ} (hn : n ≠ 0) (hn2 : n ≤ 2) (is : Fin n → FLabT L N) :
    dirDeriv (negLogDetT tg G b (expField B)) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is) =
      -iteratedFDeriv ℝ n (fun A => Real.log (mR tg G b (expField B) A).det) 0 fun r => atLink (YMFlow.Lib.Critical.lk is r) (YMFlow.Lib.Critical.bs is r) := by
  have hR := fun φ φ' => mR_smooth tg G b B φ φ' 2
  have h0 := mR_zero hG hU
  have hs : ContDiffAt ℝ n (fun A => Real.log (mR tg G b (expField B) A).det) 0 :=
    (YMFlow.Lib.Taylor.contDiffAt_logdet hR h0).of_le (by exact_mod_cast hn2)
  have hev : negLogDetT tg G b (expField B) =ᶠ[𝓝 0] fun A => -Real.log (mR tg G b (expField B) A).det +
      -(Real.log ((mM tg G b (expField B) 0).transpose * mM tg G b (expField B) 0).det / 2) := by
    filter_upwards [YMFlow.Lib.Taylor.det_ev hR h0] with A ⟨hA, _⟩
    exact negLogDet_eq hG hU A hA
  have hs' : ContDiffAt ℝ n (negLogDetT tg G b (expField B)) 0 :=
    (hs.neg.add contDiffAt_const).congr_of_eventuallyEq hev
  rw [YMFlow.Lib.Critical.dirDeriv_eq_iter hs', (hev.iteratedFDeriv ℝ n).eq_of_nhds, fun_iteratedFDeriv_add_apply hs.neg contDiffAt_const,
    iteratedFDeriv_const_of_ne hn]
  have h1 : iteratedFDeriv ℝ n (fun A => -Real.log (mR tg G b (expField B) A).det) 0 =
      -iteratedFDeriv ℝ n (fun A => Real.log (mR tg G b (expField B) A).det) 0 := iteratedFDeriv_neg_apply
  rw [h1]
  simp

omit [Fintype {τ // tg.comp τ}] hG hU in
theorem trace_QT {n : ℕ} (is : Fin n → FLabT L N) : ∑ φ : Lib.Laplace.IntLab b L N, (∑ i, gaugeNT tg G b (expField B) φ.1 i *
    gDer is i φ.1 B) = ∑ j, QT tg G b B is j j := by
  rw [sum_IG (b := b) (fun φ => ∑ i, gaugeNT tg G b (expField B) φ i * gDer is i φ B) fun φ hφ =>
    Finset.sum_eq_zero fun i _ => by unfold gaugeNT; rw [if_pos hφ, zero_mul], Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun φ _ => mul_comm _ _

/-- **The vertex of order one.** -/
theorem logdet_vertex_one (is : Fin 1 → FLabT L N) :
    dirDeriv (negLogDetT tg G b (expField B)) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is) = -∑ j, QT tg G b B is j j := by
  have e : (fun r => atLink (YMFlow.Lib.Critical.lk is r) (YMFlow.Lib.Critical.bs is r) : Fin 1 → Field (Torus L) (Lie N)) = ![atLink (YMFlow.Lib.Critical.lk is 0) (YMFlow.Lib.Critical.bs is 0)] := by
    funext r; fin_cases r; rfl
  rw [logdet_dir hG hU one_ne_zero (by norm_num) is, e, YMFlow.Lib.Taylor.logdet_one (fun φ φ' => mR_smooth tg G b B φ φ' 2) (mR_zero hG hU),
    ← trace_QT (tg := tg) (G := G) (b := b) (B := B) is]
  congr 1
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← e, mR_deriv]

/-- **The vertex of order two.** -/
theorem logdet_vertex_two (is : Fin 2 → FLabT L N) :
    dirDeriv (negLogDetT tg G b (expField B)) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is) = -∑ j, QT tg G b B is j j +
      ∑ j, ∑ j', QT tg G b B ![is 0] j j' * QT tg G b B ![is 1] j' j := by
  have e : (fun r => atLink (YMFlow.Lib.Critical.lk is r) (YMFlow.Lib.Critical.bs is r) : Fin 2 → Field (Torus L) (Lie N)) =
      ![atLink (YMFlow.Lib.Critical.lk is 0) (YMFlow.Lib.Critical.bs is 0), atLink (YMFlow.Lib.Critical.lk is 1) (YMFlow.Lib.Critical.bs is 1)] := by
    funext r; fin_cases r <;> rfl
  have e1 : ∀ i : FLabT L N, (![atLink i.1 (lieBasis N i.2)] : Fin 1 → Field (Torus L) (Lie N)) =
      fun r => atLink (YMFlow.Lib.Critical.lk ![i] r) (YMFlow.Lib.Critical.bs ![i] r) := fun i => by funext r; fin_cases r; rfl
  rw [logdet_dir hG hU two_ne_zero le_rfl is, e, YMFlow.Lib.Taylor.logdet_two (fun φ φ' => mR_smooth tg G b B φ φ' 2) (mR_zero hG hU),
    neg_sub, ← trace_QT (tg := tg) (G := G) (b := b) (B := B) is, sub_eq_add_neg, add_comm]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [← e, mR_deriv]
  · have e2 : ∀ r, (![atLink (YMFlow.Lib.Critical.lk is r) (YMFlow.Lib.Critical.bs is r)] : Fin 1 → Field (Torus L) (Lie N)) =
        fun r' => atLink (YMFlow.Lib.Critical.lk ![is r] r') (YMFlow.Lib.Critical.bs ![is r] r') := fun r => e1 (is r)
    simp only [e2, mR_deriv]
    set n := gaugeNT tg G b (expField B)
    have hn : ∀ φ i, InCoarseT b φ.1 → n φ i = 0 := fun φ i hφ => if_pos hφ
    rw [sum_IG (b := b) (fun φ => ∑ φ' : Lib.Laplace.IntLab b L N, (∑ i, n φ i * gDer ![is 0] i φ'.1 B) *
      ∑ i, n φ'.1 i * gDer ![is 1] i φ B) fun φ hφ => Finset.sum_eq_zero fun φ' _ => by simp [hn φ _ hφ]]
    have h3 : ∀ φ, (∑ φ' : Lib.Laplace.IntLab b L N, (∑ i, n φ i * gDer ![is 0] i φ'.1 B) * ∑ i, n φ'.1 i * gDer ![is 1] i φ B) =
        ∑ φ', (∑ i, n φ i * gDer ![is 0] i φ' B) * ∑ i, n φ' i * gDer ![is 1] i φ B := fun φ =>
      sum_IG (b := b) (fun φ' => (∑ i, n φ i * gDer ![is 0] i φ' B) * ∑ i, n φ' i * gDer ![is 1] i φ B)
        fun φ' hφ' => by simp [hn φ' _ hφ']
    rw [Finset.sum_congr rfl fun φ _ => h3 φ]
    simp only [QT, Finset.sum_mul_sum]
    calc _ = ∑ φ, ∑ φ', ∑ i, ∑ j, n φ i * gDer ![is 0] i φ' B * (n φ' j * gDer ![is 1] j φ B) := rfl
      _ = ∑ φ, ∑ i, ∑ φ', ∑ j, n φ i * gDer ![is 0] i φ' B * (n φ' j * gDer ![is 1] j φ B) :=
          Finset.sum_congr rfl fun φ _ => Finset.sum_comm
      _ = ∑ i, ∑ φ, ∑ j, ∑ φ', n φ i * gDer ![is 0] i φ' B * (n φ' j * gDer ![is 1] j φ B) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun φ _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ φ, ∑ φ', n φ i * gDer ![is 0] i φ' B * (n φ' j * gDer ![is 1] j φ B) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun φ' _ => Finset.sum_congr rfl fun φ _ => by ring

end Derivatives

end YMFlow.M3.Proofs.FieldEnergyS
