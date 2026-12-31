module

public import YMFlow.M1.Proofs.ManySteps.Sums
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Forms
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Resolvent.Resolvent05

/-!
# Kernel bounds for the proof of ManySteps

Row sums of `J_{m,j}` with polynomial weights (from Statement 4.16 (iii)), the action on fields of
polynomial growth, composition of kernels and of their actions.
-/

@[expose] public section

noncomputable section

open YMFlow

namespace YMFlow.M1.ManySteps

/-- The decay of the multi-step kernels, Statement 4.16 (iii). -/
def JDecay (p : BlockParams) (c C : ℝ) : Prop :=
  ∀ (m j : ℕ) (e f : Link ℤ), |Jmulti p m j e f| ≤
    C ^ j * Real.exp (-(c * (pdist e.1 (coarseZ (p.b ^ j) f.1) : ℝ) / (p.b : ℝ) ^ j))

/-- Row sums of `J_{m,j}` with polynomial weights. -/
theorem jrow {p : BlockParams} {c C : ℝ} (hb : 1 ≤ p.b) (hc : 0 < c) (hC : 0 < C)
    (hL : JDecay p c C) (j q : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ (m : ℕ) (e : Link ℤ),
      Summable (fun f : Link ℤ => |Jmulti p m j e f| * (1 + (pdist f.1 0 : ℝ)) ^ q) ∧
      ∑' f : Link ℤ, |Jmulti p m j e f| * (1 + (pdist f.1 0 : ℝ)) ^ q ≤
        R * (1 + (pdist e.1 0 : ℝ)) ^ q := by
  obtain ⟨C', hC'0, hC'⟩ := link_decay_sum (p.b ^ j) (Nat.one_le_pow _ _ (by omega)) c hc q
  refine ⟨C ^ j * C', by positivity, fun m e => ?_⟩
  obtain ⟨hs, hle⟩ := hC' e
  have hb' : ∀ f : Link ℤ, |Jmulti p m j e f| * (1 + (pdist f.1 0 : ℝ)) ^ q ≤
      C ^ j * (Real.exp (-(c * (pdist e.1 (coarseZ (p.b ^ j) f.1) : ℝ) / ((p.b ^ j : ℕ) : ℝ))) *
        (1 + (pdist f.1 0 : ℝ)) ^ q) := by
    intro f
    have := hL m j e f
    rw [← Nat.cast_pow] at this
    calc |Jmulti p m j e f| * (1 + (pdist f.1 0 : ℝ)) ^ q
        ≤ (C ^ j * Real.exp (-(c * (pdist e.1 (coarseZ (p.b ^ j) f.1) : ℝ) / ((p.b ^ j : ℕ) : ℝ)))) *
            (1 + (pdist f.1 0 : ℝ)) ^ q := by gcongr
      _ = _ := by ring
  have hs' : Summable fun f : Link ℤ => |Jmulti p m j e f| * (1 + (pdist f.1 0 : ℝ)) ^ q :=
    Summable.of_nonneg_of_le (fun f => by positivity) hb' (hs.mul_left _)
  refine ⟨hs', ?_⟩
  calc ∑' f : Link ℤ, |Jmulti p m j e f| * (1 + (pdist f.1 0 : ℝ)) ^ q
      ≤ ∑' f : Link ℤ, C ^ j * (Real.exp (-(c * (pdist e.1 (coarseZ (p.b ^ j) f.1) : ℝ) /
          ((p.b ^ j : ℕ) : ℝ))) * (1 + (pdist f.1 0 : ℝ)) ^ q) :=
        Summable.tsum_le_tsum hb' hs' (hs.mul_left _)
    _ = C ^ j * ∑' f : Link ℤ, Real.exp (-(c * (pdist e.1 (coarseZ (p.b ^ j) f.1) : ℝ) /
          ((p.b ^ j : ℕ) : ℝ))) * (1 + (pdist f.1 0 : ℝ)) ^ q := tsum_mul_left
    _ ≤ C ^ j * (C' * (1 + (pdist e.1 0 : ℝ)) ^ q) := by gcongr
    _ = _ := by ring

/-- The weighted row sums of a kernel are bounded by a polynomial in the row index. -/
def RowQ (K : Kern) (q : ℕ) (R : ℝ) : Prop :=
  ∀ e : Link ℤ, Summable (fun f : Link ℤ => |K e f| * (1 + (pdist f.1 0 : ℝ)) ^ q) ∧
    ∑' f : Link ℤ, |K e f| * (1 + (pdist f.1 0 : ℝ)) ^ q ≤ R * (1 + (pdist e.1 0 : ℝ)) ^ q

theorem RowQ.nonneg {K : Kern} {q : ℕ} {R : ℝ} (h : RowQ K q R) : 0 ≤ R := by
  have h1 := (h ⟨0, 0⟩).2
  have h2 : 0 ≤ ∑' f : Link ℤ, |K ⟨0, 0⟩ f| * (1 + (pdist f.1 0 : ℝ)) ^ q :=
    tsum_nonneg fun _ => by positivity
  have h3 : (0 : ℝ) < 1 + (pdist (⟨0, 0⟩ : Link ℤ).1 0 : ℝ) := by positivity
  by_contra hR
  push Not at hR
  have : R * (1 + (pdist (⟨0, 0⟩ : Link ℤ).1 0 : ℝ)) ^ q < 0 := mul_neg_of_neg_of_pos hR (by positivity)
  linarith

theorem RowQ.entry_le {K : Kern} {q : ℕ} {R : ℝ} (h : RowQ K q R) (e f : Link ℤ) :
    |K e f| ≤ R * (1 + (pdist e.1 0 : ℝ)) ^ q := by
  obtain ⟨hs, hle⟩ := h e
  have h1 : |K e f| * (1 + (pdist f.1 0 : ℝ)) ^ q ≤
      ∑' f : Link ℤ, |K e f| * (1 + (pdist f.1 0 : ℝ)) ^ q :=
    hs.le_tsum f (fun g _ => by positivity)
  have h2 : |K e f| ≤ |K e f| * (1 + (pdist f.1 0 : ℝ)) ^ q := by
    have : (1 : ℝ) ≤ (1 + (pdist f.1 0 : ℝ)) ^ q :=
      one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) (pdist f.1 0); linarith)
    nlinarith [abs_nonneg (K e f)]
  linarith

/-- The action of a kernel on a field with polynomially bounded values: the series converge
absolutely and the result is polynomially bounded. -/
theorem act_bound {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
    {K : Kern} {q : ℕ} {R CB : ℝ} (hK : RowQ K q R) (B : Field ℤ M) (hB0 : 0 ≤ CB)
    (hB : ∀ f, ‖B f‖ ≤ CB * (1 + (pdist f.1 0 : ℝ)) ^ q) (e : Link ℤ) :
    Summable (fun f => ‖K e f • B f‖) ∧ ‖K.act B e‖ ≤ CB * R * (1 + (pdist e.1 0 : ℝ)) ^ q := by
  obtain ⟨hs, hle⟩ := hK e
  have hb : ∀ f, ‖K e f • B f‖ ≤ CB * (|K e f| * (1 + (pdist f.1 0 : ℝ)) ^ q) := by
    intro f
    rw [norm_smul, Real.norm_eq_abs]
    calc |K e f| * ‖B f‖ ≤ |K e f| * (CB * (1 + (pdist f.1 0 : ℝ)) ^ q) := by gcongr; exact hB f
      _ = _ := by ring
  have hsn : Summable (fun f => ‖K e f • B f‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hs.mul_left _)
  refine ⟨hsn, ?_⟩
  unfold Kern.act
  calc ‖∑' f, K e f • B f‖ ≤ ∑' f, ‖K e f • B f‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' f, CB * (|K e f| * (1 + (pdist f.1 0 : ℝ)) ^ q) :=
        Summable.tsum_le_tsum hb hsn (hs.mul_left _)
    _ = CB * ∑' f, |K e f| * (1 + (pdist f.1 0 : ℝ)) ^ q := tsum_mul_left
    _ ≤ CB * (R * (1 + (pdist e.1 0 : ℝ)) ^ q) := by gcongr
    _ = _ := by ring

theorem GrowsPoly_act {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
    {K : Kern} {q : ℕ} {R : ℝ} (hK : RowQ K q R) {B : Field ℤ M} {CB : ℝ} (hB0 : 0 ≤ CB)
    (hB : ∀ f, ‖B f‖ ≤ CB * (1 + (pdist f.1 0 : ℝ)) ^ q) : GrowsPoly (K.act B) :=
  ⟨CB * R, q, fun e => (act_bound hK B hB0 hB e).2.trans_eq (by ring)⟩

/-- The action of a composition is the composition of the actions. -/
theorem comp_act {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
    {A C : Kern} {q : ℕ} {RA RC CB : ℝ} (hA : RowQ A q RA) (hC : RowQ C q RC) (B : Field ℤ M)
    (hB0 : 0 ≤ CB) (hB : ∀ f, ‖B f‖ ≤ CB * (1 + (pdist f.1 0 : ℝ)) ^ q) (e : Link ℤ) :
    (A.comp C).act B e = A.act (C.act B) e := by
  have hRC := hC.nonneg
  -- joint summability of the norms
  have hn0 : ∀ gf : Link ℤ × Link ℤ, 0 ≤ |A e gf.1| * |C gf.1 gf.2| * ‖B gf.2‖ := fun _ => by positivity
  have hrow : ∀ g : Link ℤ, Summable (fun f : Link ℤ => |A e g| * |C g f| * ‖B f‖) := by
    intro g
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun f => ?_)
      (((hC g).1.mul_left (|A e g| * CB)))
    calc |A e g| * |C g f| * ‖B f‖ ≤ |A e g| * |C g f| * (CB * (1 + (pdist f.1 0 : ℝ)) ^ q) := by
          gcongr; exact hB f
      _ = |A e g| * CB * (|C g f| * (1 + (pdist f.1 0 : ℝ)) ^ q) := by ring
  have hrow_le : ∀ g : Link ℤ, ∑' f : Link ℤ, |A e g| * |C g f| * ‖B f‖ ≤
      |A e g| * CB * (RC * (1 + (pdist g.1 0 : ℝ)) ^ q) := by
    intro g
    calc ∑' f : Link ℤ, |A e g| * |C g f| * ‖B f‖
        ≤ ∑' f : Link ℤ, |A e g| * CB * (|C g f| * (1 + (pdist f.1 0 : ℝ)) ^ q) :=
          Summable.tsum_le_tsum (fun f => by
            calc |A e g| * |C g f| * ‖B f‖ ≤ |A e g| * |C g f| * (CB * (1 + (pdist f.1 0 : ℝ)) ^ q) := by
                  gcongr; exact hB f
              _ = _ := by ring) (hrow g) (((hC g).1.mul_left (|A e g| * CB)))
      _ = |A e g| * CB * ∑' f : Link ℤ, |C g f| * (1 + (pdist f.1 0 : ℝ)) ^ q := tsum_mul_left
      _ ≤ _ := by gcongr; exact (hC g).2
  have hcol : Summable (fun g : Link ℤ => ∑' f : Link ℤ, |A e g| * |C g f| * ‖B f‖) := by
    refine Summable.of_nonneg_of_le (fun g => tsum_nonneg fun _ => by positivity) hrow_le ?_
    have := (hA e).1.mul_left (CB * RC)
    refine this.congr fun g => ?_
    ring
  have hjoint : Summable (fun gf : Link ℤ × Link ℤ => |A e gf.1| * |C gf.1 gf.2| * ‖B gf.2‖) :=
    (summable_prod_of_nonneg hn0).2 ⟨hrow, hcol⟩
  have hjoint' : Summable (fun gf : Link ℤ × Link ℤ => (A e gf.1 * C gf.1 gf.2) • B gf.2) := by
    refine Summable.of_norm (hjoint.congr fun gf => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
  -- the inner sums
  have hsumg : ∀ f : Link ℤ, Summable (fun g : Link ℤ => A e g * C g f) := by
    intro f
    refine Summable.of_norm_bounded ((hA e).1.mul_left RC) (fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |A e g| * |C g f| ≤ |A e g| * (RC * (1 + (pdist g.1 0 : ℝ)) ^ q) := by
          gcongr; exact hC.entry_le g f
      _ = RC * (|A e g| * (1 + (pdist g.1 0 : ℝ)) ^ q) := by ring
  have hsumf : ∀ g : Link ℤ, Summable (fun f : Link ℤ => (A e g * C g f) • B f) := by
    intro g
    refine Summable.of_norm ((hrow g).congr fun f => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
  have hCact : ∀ g, Summable (fun f => C g f • B f) := fun g =>
    Summable.of_norm (act_bound hC B hB0 hB g).1
  calc (A.comp C).act B e = ∑' f, (∑' g, A e g * C g f) • B f := rfl
    _ = ∑' f, ∑' g, (A e g * C g f) • B f := by
        refine tsum_congr fun f => ?_
        exact ((hsumg f).hasSum.smul_const (B f)).tsum_eq.symm
    _ = ∑' g, ∑' f, (A e g * C g f) • B f := by
        have := Summable.tsum_comm (f := fun (g : Link ℤ) (f : Link ℤ) => (A e g * C g f) • B f) hjoint'
        exact this
    _ = ∑' g, A e g • ∑' f, C g f • B f := by
        refine tsum_congr fun g => ?_
        simp_rw [mul_smul]
        exact (((hCact g).hasSum).const_smul (A e g)).tsum_eq
    _ = A.act (C.act B) e := rfl

/-- Associativity of the composition of kernels with bounded weighted row sums. -/
theorem comp_assoc {A B C : Kern} {RA RB RC : ℝ} (hA : RowQ A 0 RA) (hB : RowQ B 0 RB)
    (hC : RowQ C 0 RC) : (A.comp B).comp C = A.comp (B.comp C) := by
  funext e f
  have h := comp_act (M := ℝ) hA hB (fun g => C g f) (CB := RC) hC.nonneg
    (fun g => by simpa [Real.norm_eq_abs] using hC.entry_le g f) e
  simpa [Kern.act, Kern.comp, smul_eq_mul] using h

/-- `J_{m,i+i'} = J_{m,i} J_{m+i,i'}`. -/
theorem Jmulti_add {p : BlockParams} {c C : ℝ} (hb : 1 ≤ p.b) (hc : 0 < c) (hC : 0 < C)
    (hL : JDecay p c C) (m i : ℕ) : ∀ i' : ℕ,
    Jmulti p m (i + i') = (Jmulti p m i).comp (Jmulti p (m + i) i')
  | 0 => by simp [Jmulti, Lib.Resolvent.comp_idK]
  | i' + 1 => by
    obtain ⟨R0, -, hR0⟩ := jrow hb hc hC hL i 0
    obtain ⟨R1, -, hR1⟩ := jrow hb hc hC hL i' 0
    obtain ⟨R2, -, hR2⟩ := jrow hb hc hC hL 1 0
    have e1 : Jmulti p m (i + (i' + 1)) = (Jmulti p m (i + i')).comp (Jseq p (m + (i + i'))) := rfl
    rw [e1, Jmulti_add hb hc hC hL m i i']
    have e2 : Jmulti p (m + i) (i' + 1) = (Jmulti p (m + i) i').comp (Jseq p (m + i + i')) := rfl
    rw [e2, ← Nat.add_assoc]
    refine comp_assoc (RA := R0) (RB := R1) (RC := R2) (fun e => hR0 m e) (fun e => hR1 (m + i) e) ?_
    rw [← Jmulti_one]
    exact fun e => hR2 _ e

/-- Rows of a kernel with the decay of `Γ_m` (Statement 4.14). -/
theorem gamma_row {p : BlockParams} {cU CU : ℝ} (hcU : 0 < cU) (hCU : 0 ≤ CU)
    (hG : ∀ (m : ℕ) (g g' : Link ℤ), |Gseq p m g g'| ≤ CU * Real.exp (-(cU * (ldist g g' : ℝ)))) :
    ∃ RG : ℝ, 0 ≤ RG ∧ ∀ (m : ℕ), RowQ (Gseq p m) 0 RG := by
  obtain ⟨C1, hC10, hC1⟩ := link_decay_sum 1 le_rfl cU hcU 0
  refine ⟨CU * C1, by positivity, fun m e => ?_⟩
  obtain ⟨hs, hle⟩ := hC1 e
  simp only [Lib.Misc.coarseZ_one, Nat.cast_one, div_one, pow_zero, mul_one] at hs hle
  have hb : ∀ g' : Link ℤ, |Gseq p m e g'| * 1 ≤ CU * Real.exp (-(cU * (pdist e.1 g'.1 : ℝ))) := by
    intro g'
    rw [mul_one]
    exact hG m e g'
  have hs' : Summable fun g' : Link ℤ => |Gseq p m e g'| * (1 + (pdist g'.1 0 : ℝ)) ^ 0 := by
    simp only [pow_zero, mul_one]
    exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun g' => by simpa using hb g') (hs.mul_left CU)
  refine ⟨hs', ?_⟩
  simp only [pow_zero, mul_one]
  calc ∑' g', |Gseq p m e g'| ≤ ∑' g' : Link ℤ, CU * Real.exp (-(cU * (pdist e.1 g'.1 : ℝ))) :=
        Summable.tsum_le_tsum (fun g' => by simpa using hb g')
          (by simpa using hs') (hs.mul_left CU)
    _ = CU * ∑' g' : Link ℤ, Real.exp (-(cU * (pdist e.1 g'.1 : ℝ))) := tsum_mul_left
    _ ≤ CU * C1 := by gcongr

theorem jentry_le {p : BlockParams} {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hL : JDecay p c C)
    (m j : ℕ) (e f : Link ℤ) : |Jmulti p m j e f| ≤ C ^ j := by
  refine (hL m j e f).trans ?_
  have : Real.exp (-(c * (pdist e.1 (coarseZ (p.b ^ j) f.1) : ℝ) / (p.b : ℝ) ^ j)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ c * (pdist e.1 (coarseZ (p.b ^ j) f.1) : ℝ) / (p.b : ℝ) ^ j := by positivity
    linarith
  calc C ^ j * Real.exp _ ≤ C ^ j * 1 := by gcongr
    _ = C ^ j := mul_one _

/-- One term of the covariance `covMulti` is bounded uniformly. -/
theorem cov_term_bound {p : BlockParams} {c C : ℝ} (hb : 1 ≤ p.b) (hc : 0 < c) (hC : 0 < C)
    (hL : JDecay p c C) {RG : ℝ} (hRG : ∀ m, RowQ (Gseq p m) 0 RG) (j : ℕ) :
    ∃ T : ℝ, ∀ (m : ℕ) (e : Link ℤ),
      |∑' g, ∑' g', Jmulti p m j e g * Gseq p (m + j) g g' * Jmulti p m j e g'| ≤ T := by
  obtain ⟨RJ, hRJ0, hRJ⟩ := jrow hb hc hC hL j 0
  have hRG0 : 0 ≤ RG := (hRG 0).nonneg
  refine ⟨RJ * 1 * (C ^ j * RG), fun m e => ?_⟩
  have hJs : Summable fun g => |Jmulti p m j e g| := by
    simpa using (hRJ m e).1
  have hJsum : ∑' g, |Jmulti p m j e g| ≤ RJ := by
    simpa using (hRJ m e).2
  have hinner : ∀ g, Summable (fun g' => ‖Jmulti p m j e g * Gseq p (m + j) g g' * Jmulti p m j e g'‖) := by
    intro g
    have h1 : Summable fun g' => |Gseq p (m + j) g g'| := by simpa using (hRG (m + j) g).1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun g' => ?_) (h1.mul_left (|Jmulti p m j e g| * C ^ j))
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |Jmulti p m j e g| * |Gseq p (m + j) g g'| * |Jmulti p m j e g'|
        ≤ |Jmulti p m j e g| * |Gseq p (m + j) g g'| * C ^ j := by
          gcongr; exact jentry_le hc hC hL m j e g'
      _ = _ := by ring
  have hinner_le : ∀ g, ‖∑' g', Jmulti p m j e g * Gseq p (m + j) g g' * Jmulti p m j e g'‖ ≤
      |Jmulti p m j e g| * (C ^ j * RG) := by
    intro g
    have h1 : Summable fun g' => |Gseq p (m + j) g g'| := by simpa using (hRG (m + j) g).1
    have h2 : ∑' g', |Gseq p (m + j) g g'| ≤ RG := by simpa using (hRG (m + j) g).2
    calc ‖∑' g', Jmulti p m j e g * Gseq p (m + j) g g' * Jmulti p m j e g'‖
        ≤ ∑' g', ‖Jmulti p m j e g * Gseq p (m + j) g g' * Jmulti p m j e g'‖ :=
          norm_tsum_le_tsum_norm (hinner g)
      _ ≤ ∑' g', (|Jmulti p m j e g| * C ^ j) * |Gseq p (m + j) g g'| := by
          refine Summable.tsum_le_tsum (fun g' => ?_) (hinner g) (h1.mul_left _)
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |Jmulti p m j e g| * |Gseq p (m + j) g g'| * |Jmulti p m j e g'|
              ≤ |Jmulti p m j e g| * |Gseq p (m + j) g g'| * C ^ j := by
                gcongr; exact jentry_le hc hC hL m j e g'
            _ = _ := by ring
      _ = (|Jmulti p m j e g| * C ^ j) * ∑' g', |Gseq p (m + j) g g'| := tsum_mul_left
      _ ≤ (|Jmulti p m j e g| * C ^ j) * RG := by gcongr
      _ = _ := by ring
  have hsumg : Summable fun g => ‖∑' g', Jmulti p m j e g * Gseq p (m + j) g g' * Jmulti p m j e g'‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hinner_le (hJs.mul_right _)
  rw [← Real.norm_eq_abs]
  calc ‖∑' g, ∑' g', Jmulti p m j e g * Gseq p (m + j) g g' * Jmulti p m j e g'‖
      ≤ ∑' g, ‖∑' g', Jmulti p m j e g * Gseq p (m + j) g g' * Jmulti p m j e g'‖ :=
        norm_tsum_le_tsum_norm hsumg
    _ ≤ ∑' g, |Jmulti p m j e g| * (C ^ j * RG) :=
        Summable.tsum_le_tsum hinner_le hsumg (hJs.mul_right _)
    _ = (∑' g, |Jmulti p m j e g|) * (C ^ j * RG) := tsum_mul_right
    _ ≤ RJ * (C ^ j * RG) := by gcongr
    _ = _ := by ring

/-- The variances of `Z_{m,i}` are bounded, uniformly in `m` and the link. -/
theorem covMulti_diag_bound {p : BlockParams} {c C : ℝ} (hb : 1 ≤ p.b) (hc : 0 < c) (hC : 0 < C)
    (hL : JDecay p c C) {RG : ℝ} (hRG : ∀ m, RowQ (Gseq p m) 0 RG) (i : ℕ) :
    ∃ V : ℝ, ∀ (m : ℕ) (e : Link ℤ), |covMulti p m i e e| ≤ V := by
  induction i with
  | zero => exact ⟨0, fun m e => by simp [covMulti]⟩
  | succ i ih =>
    obtain ⟨V, hV⟩ := ih
    obtain ⟨T, hT⟩ := cov_term_bound hb hc hC hL hRG i
    refine ⟨V + T, fun m e => ?_⟩
    have : covMulti p m (i + 1) e e = covMulti p m i e e +
        ∑' g, ∑' g', Jmulti p m i e g * Gseq p (m + i) g g' * Jmulti p m i e g' := by
      simp only [covMulti, Finset.sum_range_succ]
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add (hV m e) (hT m e))

end YMFlow.M1.ManySteps
