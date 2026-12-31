module

public import YMFlow.Lib.SUChart.PJ3
public import YMFlow.M2.Proofs.DetInterp.Gauge

/-!
# x.detinterp, helper: `t`-kernels as Taylor data of families of matrices (Step 1)

`TDK 𝒪 F`: the coefficients of `𝒪` are the Taylor data (library `TD`) of the entries of `F t`. Products
with diagonal kernels are the Taylor data of the products of the families (the Leibniz rule `TD.mul`), and
the blocked kernel at `λt` is the Taylor data of the family at `λt`; so the blocking map of a kernel given by
a family is given by the conjugated family (`TDK_bconj`).
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc YMFlow.Lib.Taylor Matrix Filter Topology

namespace YMFlow.M2.Proofs.DetInterp

variable {ι ι' : Type}

/-- The coefficients of `𝒪` are the Taylor data of the entries of `F t`. -/
def TDK (O : TKernel ι ι') (F : ℝ → Pt ℤ → Pt ℤ → Matrix ι ι' ℝ) : Prop :=
  ∀ y y' i j, TD (fun t => F t y y' i j) (fun n => O n y y' i j)

theorem TD_comp_mul {f : ℝ → ℝ} {d : Fin 3 → ℝ} (c : ℝ) (h : TD f d) :
    TD (fun t => f (c * t)) (fun n => c ^ (n : ℕ) * d n) := by
  obtain ⟨h0, f1, hf, h1, h2⟩ := h
  have ht : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 0) := by
    have := (continuous_const_mul c).tendsto 0
    simpa using this
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c * t) c t := fun t => by
    simpa using (hasDerivAt_id' t).const_mul c
  refine ⟨by simp [h0], fun t => c * f1 (c * t), ?_, by simp [h1], ?_⟩
  · filter_upwards [ht.eventually hf] with t ht'
    exact (ht'.comp t (hl t)).congr_deriv (mul_comm _ _)
  · have h2' : HasDerivAt f1 (2 * d 2) (c * 0) := by rwa [mul_zero]
    refine ((h2'.comp 0 (hl 0)).const_mul c).congr_deriv ?_
    show c * (2 * d 2 * c) = 2 * (c ^ ((2 : Fin 3) : ℕ) * d 2)
    rw [show ((2 : Fin 3) : ℕ) = 2 from rfl]
    ring

variable [Fintype ι] [Fintype ι']

omit [Fintype ι'] in
theorem TDK_diag_mul {d : Fin 3 → Pt ℤ → Matrix ι ι ℝ} {G : ℝ → Pt ℤ → Matrix ι ι ℝ}
    (hG : ∀ y i j, TD (fun t => G t y i j) (fun n => d n y i j)) {O : TKernel ι ι'}
    {F : ℝ → Pt ℤ → Pt ℤ → Matrix ι ι' ℝ} (hO : TDK O F) :
    TDK ((diagK d).mul O) (fun t y y' => G t y * F t y y') := by
  intro y y' i j
  have h := TD.sum Finset.univ (f := fun k t => G t y i k * F t y y' k j)
    (d := fun k => tdMul (fun n => d n y i k) (fun n => O n y y' k j)) (fun k _ => (hG y i k).mul (hO y y' k j))
  convert h using 1
  · funext t; simp [Matrix.mul_apply]
  · funext n
    rw [diagK_mul, Finset.sum_apply]
    fin_cases n <;> simp [Fin.sum_univ_three, tdMul, Matrix.mul_apply, Finset.sum_add_distrib] <;> ring

omit [Fintype ι] in
theorem TDK_mul_diag {O : TKernel ι ι'} {F : ℝ → Pt ℤ → Pt ℤ → Matrix ι ι' ℝ} (hO : TDK O F)
    {d : Fin 3 → Pt ℤ → Matrix ι' ι' ℝ} {G : ℝ → Pt ℤ → Matrix ι' ι' ℝ}
    (hG : ∀ y i j, TD (fun t => G t y i j) (fun n => d n y i j)) :
    TDK (O.mul (diagK d)) (fun t y y' => F t y y' * G t y') := by
  intro y y' i j
  have h := TD.sum Finset.univ (f := fun k t => F t y y' i k * G t y' k j)
    (d := fun k => tdMul (fun n => O n y y' i k) (fun n => d n y' k j)) (fun k _ => (hO y y' i k).mul (hG y' k j))
  convert h using 1
  · funext t; simp [Matrix.mul_apply]
  · funext n
    rw [mul_diagK, Finset.sum_apply]
    fin_cases n <;> simp [Fin.sum_univ_three, tdMul, Matrix.mul_apply, Finset.sum_add_distrib] <;> ring

omit [Fintype ι] [Fintype ι'] in
theorem TDK_unique {O O' : TKernel ι ι'} {F : ℝ → Pt ℤ → Pt ℤ → Matrix ι ι' ℝ} (hO : TDK O F)
    (hO' : ∀ n y y' i j, O' n y y' i j = taylorCoeff n (fun t => F t y y' i j)) : O' = O := by
  funext n y y'
  ext i j
  rw [hO', (hO y y' i j).taylor]

variable {κ κ' : Type} [Fintype κ] [Fintype κ']

/-- The blocked family at `λt`. -/
def bkF (b : ℕ) (s : ℝ) (f : ℝ → Pt ℤ → Pt ℤ → Matrix (Fi 1 κ) (Fi 1 κ') ℝ) (t : ℝ) (y y' : Pt ℤ) :
    Matrix (Fi b κ) (Fi b κ') ℝ :=
  fun a a' => f (s * t) (fp b y a.1) (fp b y' a'.1) (0, a.2) (0, a'.2)

omit [Fintype κ] [Fintype κ'] in
/-- The blocked kernel at `λt` of a kernel of Taylor coefficients. -/
theorem TDK_bk {b : ℕ} (s : ℝ) {O : TKernel (Fi 1 κ) (Fi 1 κ')}
    {f : ℝ → Pt ℤ → Pt ℤ → Matrix (Fi 1 κ) (Fi 1 κ') ℝ}
    (hO : ∀ n x x' i j, O n x x' i j = taylorCoeff n (fun t => f t x x' i j))
    (hf : ∀ x x' i j, ∃ d, TD (fun t => f t x x' i j) d) :
    TDK (bk b (Sc s O)) (bkF b s f) := by
  intro y y' a a'
  have h := TD_comp_mul s (YMFlow.Lib.Taylor.TD.of_exists (hf (fp b y a.1) (fp b y' a'.1) (0, a.2) (0, a'.2)))
  have e : (fun n => bk b (Sc s O) n y y' a a') = fun n : Fin 3 => s ^ (n : ℕ) *
      taylorCoeff n (fun t => f t (fp b y a.1) (fp b y' a'.1) (0, a.2) (0, a'.2)) := by
    funext n
    rw [← hO]
    rfl
  rw [e]
  exact h

/-- The blocking map of a kernel given by a family. -/
theorem TDK_bconj {b : ℕ} (s : ℝ) {O : TKernel (Fi 1 κ) (Fi 1 κ')}
    {f : ℝ → Pt ℤ → Pt ℤ → Matrix (Fi 1 κ) (Fi 1 κ') ℝ}
    (hO : ∀ n x x' i j, O n x x' i j = taylorCoeff n (fun t => f t x x' i j))
    (hf : ∀ x x' i j, ∃ d, TD (fun t => f t x x' i j) d)
    {d : Fin 3 → Pt ℤ → Matrix (Fi b κ) (Fi b κ) ℝ} {G : ℝ → Pt ℤ → Matrix (Fi b κ) (Fi b κ) ℝ}
    (hG : ∀ y i j, TD (fun t => G t y i j) (fun n => d n y i j))
    {d' : Fin 3 → Pt ℤ → Matrix (Fi b κ') (Fi b κ') ℝ} {G' : ℝ → Pt ℤ → Matrix (Fi b κ') (Fi b κ') ℝ}
    (hG' : ∀ y i j, TD (fun t => G' t y i j) (fun n => d' n y i j)) :
    TDK (bconj b s d d' O) (fun t y y' => G t y *
      (bkF b s f t y y' * (G' t y').transpose)) := by
  unfold bconj
  rw [diagK_adj]
  exact TDK_diag_mul hG (TDK_mul_diag (TDK_bk s hO hf) fun y i j => hG' y j i)

end YMFlow.M2.Proofs.DetInterp
