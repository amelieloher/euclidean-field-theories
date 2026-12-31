module

public import YMFlow.M2.Proofs.BlockSymbols.Bd
public import YMFlow.M2.Proofs.BlockSymbols.Rs
public import YMFlow.Lib.Misc.Misc25
import YMFlow.Lib.OneStep.OneStep01

/-!
# x.blocksymbols: uniformly bounded families of covariant `t`-kernels

`BC A A' O`: the members `O l` of the family are covariant and every derivative in `k` of their symbols `𝒪̂_0, 𝒪̂_1, 𝒪̂_2`
is bounded uniformly in the parameter `l` on the box. The class contains the families with one exponential decay bound
(`BC.of_decay`) and the constant maps (`BC.of_const`), and it is closed under sums, bounded multiples, adjoints, products
(the Moyal rule of l.covariant (i)), blocks, and inverses with a uniform bound at `t = 0` (`BC.inv`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2 YMFlow.Lib.Torus
open scoped ContDiff Matrix

variable {ι ι' ι'' κ Λ : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] [Fintype κ]

/-- The family `A` of the matrices `ad_X`: antisymmetric and uniformly bounded. -/
structure AdOk (A : Λ → Matrix ι ι ℝ) : Prop where
  anti : ∀ l, (A l).transpose = -(A l)
  bdd : ∃ B : ℝ, ∀ l, YMFlow.Lib.Misc.mb ((A l).map ((↑) : ℝ → ℂ)) ≤ B

/-- Covariant `t`-kernels whose symbols are bounded with all derivatives, uniformly in the parameter. -/
def BC (A : Λ → Matrix ι ι ℝ) (A' : Λ → Matrix ι' ι' ℝ) (O : Λ → TKernel ι ι') : Prop :=
  ∃ Oz : Λ → Pt ℤ → Fin 3 → Matrix ι ι' ℝ, (∀ l, (O l).IsCovariantWith (A l) (A' l) (Oz l)) ∧
    ∀ (n : Fin 3) (r : ℕ), OS (one1 Λ) r 0 fun l => tSymbol (Oz l) n

variable {A : Λ → Matrix ι ι ℝ} {A' : Λ → Matrix ι' ι' ℝ} {A'' : Λ → Matrix ι'' ι'' ℝ} {C : Λ → Matrix κ κ ℝ}

theorem BC.cov {O : Λ → TKernel ι ι'} (h : BC A A' O) (l : Λ) : IsCov (A l) (A' l) (O l) := by
  obtain ⟨Oz, hO, -⟩ := h
  exact ⟨_, hO l⟩

theorem BC.os0 {O : Λ → TKernel ι ι'} (h : BC A A' O) (r : ℕ) : OS (one1 Λ) r 0 fun l => rs (O l) := by
  obtain ⟨Oz, hO, hb⟩ := h
  simpa only [sym0_eq (hO _)] using hb 0 r

theorem BC.congr {O P : Λ → TKernel ι ι'} (h : BC A A' O) (e : ∀ l, P l = O l) : BC A A' P := by
  rw [show P = O from funext e]; exact h

theorem BC.add {O P : Λ → TKernel ι ι'} (h : BC A A' O) (h' : BC A A' P) : BC A A' fun l => O l + P l := by
  obtain ⟨Oz, hO, hb⟩ := h
  obtain ⟨Pz, hP, hb'⟩ := h'
  refine ⟨fun l => Oz l + Pz l, fun l => YMFlow.Lib.Taylor.isCovariantWith_add (hO l) (hP l), fun n r => ?_⟩
  refine ((hb n r).add (hb' n r)).congr fun l k => ?_
  ext i j
  simp only [tSymbol, Matrix.add_apply, Pi.add_apply, Complex.ofReal_add, add_mul]
  exact ((YMFlow.Lib.Misc.dom4 _ _ _ _ _ _ (hO l) n i j).1 k).1.of_norm.tsum_add
    ((YMFlow.Lib.Misc.dom4 _ _ _ _ _ _ (hP l) n i j).1 k).1.of_norm

theorem tSymbol_smul' {ι ι' : Type} (r : ℝ) (Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ) (n : Fin 3) (k : Dir → ℝ) :
    tSymbol (fun z n => r • Oz z n) n k = (r : ℂ) • tSymbol Oz n k := by
  ext i j
  simp only [tSymbol, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, tsum_mul_left]

theorem BC.smul [DecidableEq ι] {O : Λ → TKernel ι ι'} (h : BC A A' O) {r : Λ → ℝ} {B : ℝ} (hr : ∀ l, |r l| ≤ B) :
    BC A A' fun l => r l • O l := by
  obtain ⟨Oz, hO, hb⟩ := h
  refine ⟨fun l z n => r l • Oz l z n, fun l => YMFlow.Lib.Misc.cov_smul (r l) (hO l), fun n s => ?_⟩
  exact (os_smulb eok_one hr (hb n s)).congr fun l k => tSymbol_smul' _ _ _ _

theorem BC.sub [DecidableEq ι] {O P : Λ → TKernel ι ι'} (h : BC A A' O) (h' : BC A A' P) :
    BC A A' fun l => O l - P l :=
  (h.add (h'.smul (r := fun _ => -1) (B := 1) (by simp))).congr fun l => by simp [sub_eq_add_neg]

theorem BC.adj (hA : AdOk A) (hA' : AdOk A') {O : Λ → TKernel ι ι'} (h : BC A A' O) :
    BC A' A fun l => (O l).adj := by
  obtain ⟨Oz, hO, hb⟩ := h
  have hc := fun l => YMFlow.Lib.Misc.cov_adj_real (hA.anti l) (hA'.anti l) (hO l)
  exact ⟨_, hc, fun n r => (os_ct (hb n r)).congr fun l k =>
    YMFlow.Lib.Misc.adj_symbol (hA.anti l) (hA'.anti l) (hO l) (hc l) n k⟩

/-- The Moyal rule (l.covariant (i)). -/
theorem BC.mul (hA : AdOk A) {O : Λ → TKernel ι ι'} {P : Λ → TKernel ι' ι''}
    (h : BC A A' O) (h' : BC A' A'' P) : BC A A'' fun l => (O l).mul (P l) := by
  have hc := fun l => YMFlow.Lib.Misc.isCov_mul (h.cov l) (h'.cov l)
  choose Qz hQ using hc
  obtain ⟨Oz, hO, hb⟩ := h
  obtain ⟨Pz, hP, hb'⟩ := h'
  obtain ⟨B, hB⟩ := hA.bdd
  have hs := fun l k => YMFlow.Lib.Misc.prod_symbol (hO l) (hP l) (hQ l) k
  have m0 : ∀ a b : Fin 3, ∀ r, OS (one1 Λ) r 0 fun l k => tSymbol (Oz l) a k * tSymbol (Pz l) b k := fun a b r =>
    os_one_shift 0 ((hb a r).mul eok_one (hb' b r))
  have m1 : ∀ a b : Fin 3, ∀ r, OS (one1 Λ) r 0 fun l => moyal1 (A l) (tSymbol (Oz l) a) (tSymbol (Pz l) b) :=
    fun a b r => os_one_shift 0 (OS.moyal1 eok_one hB (hb a (r + 1)) (hb' b (r + 1)))
  have m2 : ∀ a b : Fin 3, ∀ r, OS (one1 Λ) r 0 fun l => moyal2 (A l) (tSymbol (Oz l) a) (tSymbol (Pz l) b) :=
    fun a b r => os_one_shift 0 (OS.moyal2 eok_one hB (hb a (r + 2)) (hb' b (r + 2)))
  refine ⟨Qz, hQ, fun n r => ?_⟩
  fin_cases n
  · exact (m0 0 0 r).congr fun l k => (hs l k).1
  · exact (((m0 0 1 r).add (m0 1 0 r)).add (m1 0 0 r)).congr fun l k => (hs l k).2.1
  · exact (((((m0 0 2 r).add (m0 1 1 r)).add (m0 2 0 r)).add (m1 0 1 r)).add (m1 1 0 r)).add (m2 0 0 r)
      |>.congr fun l k => (hs l k).2.2

/-! ## Decay, constants, blocks -/

omit [Fintype ι] [Fintype ι'] in
theorem momDeriv_tSymbol {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} {a C₀ : ℝ} (ha : 0 < a) (hC : 0 ≤ C₀)
    (h : ∀ z n i j, |Oz z n i j| ≤ C₀ * Real.exp (-(a * pdist z 0))) (n : Fin 3) (j : Dir) :
    momDeriv (tSymbol Oz n) j = fun k => Complex.I • tSymbol (fun z n => ((z j : ℤ) : ℝ) • Oz z n) n k := by
  have hed : YMFlow.Lib.Series.ED fun z => YMFlow.Lib.Misc.cC (Oz z n) :=
    ⟨a, C₀, ha, hC, fun z i i' => by
      simp only [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]; exact h z n i i'⟩
  rw [YMFlow.Lib.Misc.tSymbol_eq, YMFlow.Lib.Misc.momDeriv_sym hed]
  funext k; ext i i'
  simp only [YMFlow.Lib.Series.sym, YMFlow.Lib.Misc.wt, tSymbol, Pi.smul_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Complex.ofReal_mul]
  rw [← tsum_mul_left]
  exact tsum_congr fun z => by ring

/-- One exponential bound of the coefficients bounds every derivative of the symbols. -/
theorem os_of_decay (r : ℕ) {Oz : Λ → Pt ℤ → Fin 3 → Matrix ι ι' ℝ} {a C₀ : ℝ} (ha : 0 < a) (hC : 0 ≤ C₀)
    (h : ∀ l z n i j, |Oz l z n i j| ≤ C₀ * Real.exp (-(a * pdist z 0))) (n : Fin 3)
    (hs : ∀ l, Sm (tSymbol (Oz l) n)) : OS (one1 Λ) r 0 fun l => tSymbol (Oz l) n := by
  induction r generalizing Oz a C₀ with
  | zero =>
    refine ⟨hs, Fintype.card ι * (Fintype.card ι' * (C₀ * YMFlow.Lib.Series.sumS 0 a)), fun l k _ => ?_⟩
    rw [zpow_zero, mul_one]
    exact mN_le_of_entry _ fun i j => norm_tSymbol_le ha (h l) n k i j
  | succ r ih =>
    have h0 := ih ha hC h hs
    refine OS.mk' h0.toZero fun j => ?_
    have hd := fun l => momDeriv_tSymbol ha hC (h l) n j
    have hs' : ∀ l, Sm (tSymbol (fun z n => ((z j : ℤ) : ℝ) • Oz l z n) n) := fun l => by
      have e : tSymbol (fun z n => ((z j : ℤ) : ℝ) • Oz l z n) n =
          fun k => (-Complex.I) • momDeriv (tSymbol (Oz l) n) j k := by
        funext k; rw [hd l, smul_smul]; simp
      rw [e]; exact ((hs l).deriv j).smul _
    have hb : ∀ l z n i i', |(((z j : ℤ) : ℝ) • Oz l z n) i i'| ≤
        C₀ * YMFlow.Lib.Series.powA 1 a * Real.exp (-(a / 2 * pdist z 0)) := by
      intro l z n i i'
      have hp := YMFlow.Lib.Series.pdist_nonneg' z 0
      have h1 := YMFlow.Lib.LatticeSym.abs_le_pdist z j
      have h2 := YMFlow.Lib.Series.pow_exp_le 1 ha hp
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
      calc |((z j : ℤ) : ℝ)| * |Oz l z n i i'|
          ≤ (1 + (pdist z 0 : ℝ)) ^ 1 * (C₀ * Real.exp (-(a * pdist z 0))) := by
            rw [pow_one]
            exact mul_le_mul (h1.trans (by linarith)) (h l z n i i') (abs_nonneg _) (by linarith)
        _ = C₀ * ((1 + (pdist z 0 : ℝ)) ^ 1 * Real.exp (-(a * pdist z 0))) := by ring
        _ ≤ C₀ * (YMFlow.Lib.Series.powA 1 a * Real.exp (-(a / 2 * pdist z 0))) :=
            mul_le_mul_of_nonneg_left h2 hC
        _ = _ := by ring
    have h1 := (ih (half_pos ha) (mul_nonneg hC (YMFlow.Lib.Series.powA_nonneg 1 ha)) hb hs').smul Complex.I
    exact os_one_shift _ (h1.congr fun l k => by rw [hd l])

theorem sm_cov {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ} {a : Matrix ι ι ℝ} {a' : Matrix ι' ι' ℝ}
    (h : O.IsCovariantWith a a' Oz) (n : Fin 3) : Sm (tSymbol Oz n) := fun i j =>
  contDiff_infty.2 fun m => ((YMFlow.Lib.Misc.cov_regular h).2 n).1 i j m

theorem BC.of_decay {O : Λ → TKernel ι ι'} (hO : ∀ l, IsCov (A l) (A' l) (O l))
    (h : ∃ a C₀ : ℝ, 0 < a ∧ 0 ≤ C₀ ∧ ∀ l Oz, (O l).IsCovariantWith (A l) (A' l) Oz →
      ∀ z n i j, |Oz z n i j| ≤ C₀ * Real.exp (-(a * pdist z 0))) : BC A A' O := by
  choose Oz hOz using hO
  obtain ⟨a, C₀, ha, hC, hb⟩ := h
  exact ⟨Oz, hOz, fun n r => os_of_decay r ha hC (fun l => hb l _ (hOz l)) n fun l => sm_cov (hOz l) n⟩

/-- A map with constant symbol, the same for all parameters. -/
theorem BC.of_const {O : TKernel ι ι'} (h : ∀ l, ConstCov (A l) (A' l) O) : BC A A' fun _ => O := by
  choose Oz hO hz using h
  refine ⟨Oz, hO, fun n r => ?_⟩
  set M : Matrix ι ι' ℂ := if n = 0 then (O 0 0 0).map ((↑) : ℝ → ℂ) else 0
  refine (OS.const (e := one1 Λ) (fun _ => M) (fun _ => le_rfl) r).congr fun l k => ?_
  ext i j
  simp only [tSymbol]
  rw [tsum_eq_single 0 fun z hzne => by rw [hz l z n (Or.inl hzne)]; simp, Lib.OneStep.ewave_zero, mul_one]
  by_cases hn : n = 0
  · subst hn; simp [M, coeff0 (hO l)]
  · rw [hz l 0 n (Or.inr hn)]; simp [M, hn]

theorem BC.one [DecidableEq ι] : BC A A fun _ => (TKernel.one : TKernel ι ι) :=
  BC.of_const fun _ => YMFlow.Lib.Taylor.constCov_of 1 (by simp) fun n y y' => by simp [TKernel.one]

theorem BC.zero : BC A A' fun _ => (0 : TKernel ι ι') :=
  BC.of_const fun _ => YMFlow.Lib.Taylor.constCov_of 0 (by simp) fun n y y' => by simp

theorem AdOk.sum (hA : AdOk A) (hC : AdOk C) : AdOk fun l => adSum (A l) (C l) := by
  refine ⟨fun l => YMFlow.Lib.Misc.adS_anti (hA.anti l) (hC.anti l), ?_⟩
  obtain ⟨B, hB⟩ := hA.bdd
  obtain ⟨B', hB'⟩ := hC.bdd
  refine ⟨B + B', fun l => ?_⟩
  refine le_trans (le_of_eq ?_) (add_le_add (hB l) (hB' l))
  simp [YMFlow.Lib.Misc.mb, adSum, Fintype.sum_sum_type]

theorem os_fromRows {n : ℕ} {p : ℤ} {e : Λ → ℝ} (he : EOk e) [DecidableEq ι] [DecidableEq κ] {F : Λ → MF ι ι'} {G : Λ → MF κ ι'}
    (hF : OS e n p F) (hG : OS e n p G) : OS e n p fun l k => Matrix.fromRows (F l k) (G l k) := by
  have h1 := (OS.const (e := e) (fun _ => Matrix.fromRows (1 : Matrix ι ι ℂ) (0 : Matrix κ ι ℂ))
    (fun _ => le_rfl) n).mul he hF
  have h2 := (OS.const (e := e) (fun _ => Matrix.fromRows (0 : Matrix ι κ ℂ) (1 : Matrix κ κ ℂ))
    (fun _ => le_rfl) n).mul he hG
  rw [zero_add] at h1 h2
  refine (h1.add h2).congr fun l k => ?_
  ext i j
  rcases i with i | i <;> simp [Matrix.fromRows_mul]

theorem BC.fromRows [DecidableEq ι] [DecidableEq κ] {O : Λ → TKernel ι ι'} {P : Λ → TKernel κ ι'}
    (h : BC A A' O) (h' : BC C A' P) : BC (fun l => adSum (A l) (C l)) A' fun l => TKernel.fromRows (O l) (P l) := by
  obtain ⟨Oz, hO, hb⟩ := h
  obtain ⟨Pz, hP, hb'⟩ := h'
  refine ⟨_, fun l => cov_fromRows (hO l) (hP l), fun n r => ?_⟩
  refine (os_fromRows eok_one (hb n r) (hb' n r)).congr fun l k => ?_
  ext i j
  rcases i with i | i <;> simp [tSymbol]

theorem BC.fromCols [DecidableEq ι'] [DecidableEq κ] (hA : AdOk A) (hA' : AdOk A') (hC : AdOk C)
    {O : Λ → TKernel ι ι'} {P : Λ → TKernel ι κ}
    (h : BC A A' O) (h' : BC A C P) : BC A (fun l => adSum (A' l) (C l)) fun l => TKernel.fromCols (O l) (P l) := by
  refine (((h.adj hA hA').fromRows (h'.adj hA hC)).adj (hA'.sum hC) hA).congr fun l => ?_
  funext n y y'; ext i j
  rcases j with j | j <;> simp [TKernel.fromCols, TKernel.fromRows, TKernel.adj]

/-! ## Inverses -/

/-- The recursion (e.recursion) for `𝒪𝒢 = 1`, from the Moyal rule. -/
theorem inv_rec [DecidableEq ι] {a : Matrix ι ι ℝ} {O G : TKernel ι ι} {Oz Gz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}
    (hO : O.IsCovariantWith a a Oz) (hG : G.IsCovariantWith a a Gz) (h : O.mul G = TKernel.one) (k : Dir → ℝ) :
    tSymbol Oz 0 k * tSymbol Gz 0 k = 1 ∧
    tSymbol Gz 1 k = -(tSymbol Gz 0 k * (tSymbol Oz 1 k * tSymbol Gz 0 k +
      moyal1 a (tSymbol Oz 0) (tSymbol Gz 0) k)) ∧
    tSymbol Gz 2 k = -(tSymbol Gz 0 k * (tSymbol Oz 1 k * tSymbol Gz 1 k + tSymbol Oz 2 k * tSymbol Gz 0 k +
      moyal1 a (tSymbol Oz 0) (tSymbol Gz 1) k + moyal1 a (tSymbol Oz 1) (tSymbol Gz 0) k +
      moyal2 a (tSymbol Oz 0) (tSymbol Gz 0) k)) := by
  have h1 : (O.mul G).IsCovariantWith a a (cz ι 1) := by rw [h]; exact cov_one a
  obtain ⟨e0, e1, e2⟩ := YMFlow.Lib.Misc.prod_symbol hO hG h1 k
  rw [tSymbol_cz] at e0 e1 e2
  simp only [if_true, Complex.ofReal_one, one_smul] at e0
  have hl : tSymbol Gz 0 k * tSymbol Oz 0 k = 1 := mul_eq_one_comm.1 e0.symm
  have hc : ∀ M : Matrix ι ι ℂ, tSymbol Gz 0 k * (tSymbol Oz 0 k * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
  refine ⟨e0.symm, ?_, ?_⟩
  · rw [if_neg (by decide)] at e1
    have := congrArg (fun M => tSymbol Gz 0 k * M) e1
    simp only [Matrix.mul_zero, Matrix.mul_add, hc] at this
    rw [eq_neg_iff_add_eq_zero, this, Matrix.mul_add]; abel
  · rw [if_neg (by decide)] at e2
    have := congrArg (fun M => tSymbol Gz 0 k * M) e2
    simp only [Matrix.mul_zero, Matrix.mul_add, hc] at this
    rw [eq_neg_iff_add_eq_zero, this]; simp only [Matrix.mul_add]; abel

/-- The inverse of a uniformly bounded family is one, if its symbol at `t = 0` is bounded. -/
theorem BC.inv [DecidableEq ι] (hA : AdOk A) {O G : Λ → TKernel ι ι} (h : BC A A O)
    (hG : ∀ l, IsCov (A l) (A l) (G l)) (hOG : ∀ l, (O l).mul (G l) = TKernel.one)
    (hb : ∃ M : ℝ, ∀ l, ∀ k ∈ kbox, ∀ i j, ‖rs (G l) k i j‖ ≤ M) : BC A A G := by
  obtain ⟨Oz, hO, ho⟩ := h
  choose Gz hGz using hG
  obtain ⟨B, hB⟩ := hA.bdd
  obtain ⟨M, hM⟩ := hb
  have hr := fun l k => inv_rec (hO l) (hGz l) (hOG l) k
  have g0 : ∀ r, OS (one1 Λ) r 0 fun l => tSymbol (Gz l) 0 := fun r => by
    have := OS.inv (p := 0) eok_one (ho 0 r) (fun l => sm_cov (hGz l) 0)
      ⟨Fintype.card ι * (Fintype.card ι * M), fun l k hk => by
        beta_reduce
        rw [neg_zero, zpow_zero, mul_one, sym0_eq (hGz l)]
        exact mN_le_of_entry _ fun i j => hM l k hk i j⟩ (fun l k => (hr l k).1)
    rwa [neg_zero] at this
  have m0 : ∀ {F F' : Λ → MF ι ι}, (∀ r, OS (one1 Λ) r 0 F) → (∀ r, OS (one1 Λ) r 0 F') →
      ∀ r, OS (one1 Λ) r 0 fun l k => F l k * F' l k := fun h h' r => os_one_shift 0 ((h r).mul eok_one (h' r))
  have m1 : ∀ {F F' : Λ → MF ι ι}, (∀ r, OS (one1 Λ) r 0 F) → (∀ r, OS (one1 Λ) r 0 F') →
      ∀ r, OS (one1 Λ) r 0 fun l => moyal1 (A l) (F l) (F' l) := fun h h' r =>
    os_one_shift 0 (OS.moyal1 eok_one hB (h (r + 1)) (h' (r + 1)))
  have m2 : ∀ {F F' : Λ → MF ι ι}, (∀ r, OS (one1 Λ) r 0 F) → (∀ r, OS (one1 Λ) r 0 F') →
      ∀ r, OS (one1 Λ) r 0 fun l => moyal2 (A l) (F l) (F' l) := fun h h' r =>
    os_one_shift 0 (OS.moyal2 eok_one hB (h (r + 2)) (h' (r + 2)))
  have g1 : ∀ r, OS (one1 Λ) r 0 fun l => tSymbol (Gz l) 1 := fun r =>
    ((m0 g0 (fun r => (m0 (ho 1) g0 r).add (m1 (ho 0) g0 r)) r).neg).congr fun l k => (hr l k).2.1
  have g2 : ∀ r, OS (one1 Λ) r 0 fun l => tSymbol (Gz l) 2 := fun r =>
    ((m0 g0 (fun r => ((((m0 (ho 1) g1 r).add (m0 (ho 2) g0 r)).add (m1 (ho 0) g1 r)).add
      (m1 (ho 1) g0 r)).add (m2 (ho 0) g0 r)) r).neg).congr fun l k => (hr l k).2.2
  refine ⟨Gz, hGz, fun n r => ?_⟩
  fin_cases n
  · exact g0 r
  · exact g1 r
  · exact g2 r

end YMFlow.M2.Proofs.BlockSymbols
