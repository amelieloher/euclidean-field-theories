module

public import YMFlow.M1.Statements.Volume
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# x.xispectral, steps 1-2: the positive algebra, Cauchy–Schwarz, the shift is a contraction

The lemmas up to `B_iter` are copied from M1 (`M1/Proofs/LastStep.lean`, namespace
`YMFlow.M1.LastStep`). New: the submodule `algA`, the constants, and the contraction
`B(θF, θF) ≤ B(F, F)` by the iterated Cauchy–Schwarz inequality (05:278).
-/

public section

open MeasureTheory

namespace YMFlow.M2.Proofs.XiSpectral

open YMFlow

variable {N : ℕ}

/-! ## Cauchy–Schwarz (copied from M1 LastStep) -/

private theorem cs_sq (A : Set (Field ℤ (SU N) → ℝ))
    (Q : (Field ℤ (SU N) → ℝ) → (Field ℤ (SU N) → ℝ) → ℝ)
    (hadd : ∀ F ∈ A, ∀ F' ∈ A, ∀ G ∈ A, Q (F + F') G = Q F G + Q F' G)
    (hsm : ∀ F ∈ A, ∀ G ∈ A, ∀ c : ℝ, Q (c • F) G = c * Q F G)
    (hsy : ∀ F ∈ A, ∀ G ∈ A, Q F G = Q G F)
    (hpos : ∀ F ∈ A, 0 ≤ Q F F)
    (hA_add : ∀ F ∈ A, ∀ G ∈ A, F + G ∈ A) (hA_sm : ∀ F ∈ A, ∀ c : ℝ, c • F ∈ A)
    {F G : Field ℤ (SU N) → ℝ} (hF : F ∈ A) (hG : G ∈ A) :
    Q F G ^ 2 ≤ Q F F * Q G G := by
  have key : ∀ t : ℝ, 0 ≤ Q F F * (t * t) + (2 * Q F G) * t + Q G G := by
    intro t
    have hs := hA_sm F hF t
    have hsum := hA_add _ hs G hG
    have h1 := hpos _ hsum
    rw [hadd _ hs G hG _ hsum, hsm F hF _ hsum t, hsy F hF _ hsum, hadd _ hs G hG F hF,
      hsm F hF F hF t, hsy G hG _ hsum, hadd _ hs G hG G hG, hsm F hF G hG t,
      hsy G hG F hF] at h1
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

/-! ## The positive algebra (copied from M1 LastStep) -/

theorem mem_add {F G : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N)
    (hG : G ∈ positiveAlgebra N) : F + G ∈ positiveAlgebra N := by
  obtain ⟨hFc, hFg, Y, hY, hFd⟩ := hF
  obtain ⟨hGc, hGg, Y', hY', hGd⟩ := hG
  classical
  refine ⟨hFc.add hGc, fun g U => by simp [hFg g U, hGg g U], Y ∪ Y', ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact hY e h
    · exact hY' e h
  · intro U U' h
    simp only [Pi.add_apply]
    rw [hFd U U' fun e he => h e (by simp [he]), hGd U U' fun e he => h e (by simp [he])]

theorem mem_smul {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) (c : ℝ) :
    c • F ∈ positiveAlgebra N := by
  obtain ⟨hFc, hFg, Y, hY, hFd⟩ := hF
  refine ⟨hFc.const_smul c, fun g U => by simp [hFg g U], Y, hY, ?_⟩
  intro U U' h
  simp only [Pi.smul_apply, hFd U U' h]

/-- The constant `1` lies in the positive algebra. -/
theorem one_mem : (1 : Field ℤ (SU N) → ℝ) ∈ positiveAlgebra N :=
  ⟨continuous_const, fun _ _ => rfl, ∅, fun _ h => absurd h (Finset.notMem_empty _),
    fun _ _ _ => rfl⟩

/-- The positive algebra `𝒜_c` as a submodule. -/
@[expose] def algA (N : ℕ) : Submodule ℝ (Field ℤ (SU N) → ℝ) where
  carrier := positiveAlgebra N
  add_mem' := mem_add
  zero_mem' := by simpa using mem_smul (one_mem (N := N)) 0
  smul_mem' c _ hF := mem_smul hF c

private theorem translate_translate {G : Type} (a b : Pt ℤ) (U : Link ℤ → G) :
    translate a (translate b U) = translate (a + b) U := by
  funext e
  simp only [translate, add_assoc]

private theorem continuous_translate (v : Pt ℤ) :
    Continuous fun U : Field ℤ (SU N) => translate v U :=
  continuous_pi fun _ => continuous_apply _

private theorem translate_gaugeAct (g : Gauge ℤ N) (v : Pt ℤ) (U : Field ℤ (SU N)) :
    translate v (gaugeAct g U) = gaugeAct (fun x => g (x + v)) (translate v U) := by
  funext e
  simp only [translate, gaugeAct, Link.tgt, add_right_comm]

private theorem mem_translate' {F : Field ℤ (SU N) → ℝ} (hFc : Continuous F) (hFg : GaugeInv F)
    {Y : Finset (Link ℤ)} (hFd : DependsOn F (Y : Set (Link ℤ))) (v : Pt ℤ)
    (hv : ∀ e ∈ Y, 0 ≤ e.1 3 + v 3) : (fun U => F (translate v U)) ∈ positiveAlgebra N := by
  classical
  refine ⟨hFc.comp (continuous_translate v), fun g U => ?_,
    Y.image fun e => (e.1 + v, e.2), ?_, ?_⟩
  · simp only [translate_gaugeAct]
    exact hFg _ _
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    have := hv e' he'
    simpa using this
  · intro U U' h
    apply hFd
    intro e he
    exact h _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun e : Link ℤ => (e.1 + v, e.2)) he))

private theorem mem_translate {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) (v : Pt ℤ)
    (hv : 0 ≤ v 3) : (fun U => F (translate v U)) ∈ positiveAlgebra N := by
  obtain ⟨hFc, hFg, Y, hY, hFd⟩ := hF
  exact mem_translate' hFc hFg hFd v fun e he => by have := hY e he; omega

theorem mem_theta {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) :
    Murp.theta F ∈ positiveAlgebra N :=
  mem_translate hF (unit 3) (by simp [unit])

theorem isLocal_of_mem {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) :
    IsLocalObservable F := ⟨hF.1, hF.2.2.choose, hF.2.2.choose_spec.2⟩

private theorem iter_translate (F : Field ℤ (SU N) → ℝ) (j : ℕ) :
    Murp.theta^[j] F = fun U => F (translate (Pi.single 3 (j : ℤ)) U) := by
  induction j with
  | zero =>
    funext U
    have : translate (Pi.single 3 ((0 : ℕ) : ℤ)) U = U := by
      funext e
      simp [translate]
    show F U = F (translate _ U)
    rw [this]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext U
    simp only [Murp.theta, translate_translate]
    congr 1
    congr 1
    have : (unit 3 : Pt ℤ) = Pi.single 3 1 := rfl
    rw [this, ← Pi.single_add]
    push_cast
    rfl

private theorem mem_iter {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) (j : ℕ) :
    Murp.theta^[j] F ∈ positiveAlgebra N := by
  induction j with
  | zero => simpa using hF
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact mem_theta ih

variable {μ : ProbabilityMeasure (Field ℤ (SU N))}

theorem cs_B (hP : Murp.Props μ) {F G : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N)
    (hG : G ∈ positiveAlgebra N) : Murp.B μ F G ^ 2 ≤ Murp.B μ F F * Murp.B μ G G :=
  cs_sq _ (Murp.B μ) (fun F hF F' hF' G hG => (hP.2.2.1 F hF F' hF' G hG 0).1)
    (fun F hF G hG c => (hP.2.2.1 F hF F hF G hG c).2.1)
    (fun F hF G hG => (hP.2.1 F hF G hG).1) (fun F hF => (hP.2.2.2 F hF).1)
    (fun _ hF _ hG => mem_add hF hG) (fun _ hF c => mem_smul hF c) hF hG

private theorem B_iter (hP : Murp.Props μ) (k : ℕ) :
    ∀ F ∈ positiveAlgebra N, ∀ G ∈ positiveAlgebra N,
      Murp.B μ (Murp.theta^[k] F) G = Murp.B μ F (Murp.theta^[k] G) := by
  induction k with
  | zero => intro F _ G _; simp
  | succ k ih =>
    intro F hF G hG
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ih _ (mem_theta hF) G hG]
    exact (hP.2.1 F hF _ (mem_iter hG k)).2.2.2

/-! ## The shift is a contraction (05:278) -/

/-- `B(G, G) ≤ M²` if `|G| ≤ M`. -/
private theorem B_le_of_bound {G : Field ℤ (SU N) → ℝ} {M : ℝ} (hM : ∀ U, |G U| ≤ M) :
    Murp.B μ G G ≤ M * M := by
  have h : ∀ᵐ U ∂(μ : Measure (Field ℤ (SU N))), ‖G (reflect4.pull U) * G U‖ ≤ M * M :=
    Filter.Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM _) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hM U))
  have := norm_integral_le_of_norm_le_const h
  simp only [probReal_univ, mul_one] at this
  exact (le_abs_self _).trans (by simpa [Murp.B, Real.norm_eq_abs] using this)

/-- The numbers `q_n = B(θⁿF, θⁿF)` are bounded. -/
private theorem iter_bounded {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) :
    ∃ M : ℝ, ∀ n, Murp.B μ (Murp.theta^[n] F) (Murp.theta^[n] F) ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := Field ℤ (SU N))).exists_bound_of_continuousOn
    hF.1.continuousOn
  refine ⟨M * M, fun n => B_le_of_bound fun U => ?_⟩
  rw [iter_translate]
  simpa [Real.norm_eq_abs] using hM _ (Set.mem_univ _)

/-- The real lemma: `q ≥ 0` bounded with `q_m² ≤ q_0 q_{2m}` gives `q_1 ≤ q_0`. -/
private theorem real_contraction (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) (M : ℝ) (hM : ∀ n, q n ≤ M)
    (hcs : ∀ m, q m ^ 2 ≤ q 0 * q (2 * m)) : q 1 ≤ q 0 := by
  rcases (hq 0).lt_or_eq with h0 | h0
  · have hind : ∀ j : ℕ, q 1 ^ 2 ^ j * q 0 ≤ q 0 ^ 2 ^ j * q (2 ^ j) := by
      intro j
      induction j with
      | zero => simp [mul_comm]
      | succ j ih =>
        have hA : 0 ≤ q 1 ^ 2 ^ j * q 0 := mul_nonneg (pow_nonneg (hq 1) _) (hq 0)
        have h2 := pow_le_pow_left₀ hA ih 2
        have h3 := hcs (2 ^ j)
        have h4 : (q 1 ^ 2 ^ (j + 1) * q 0) * q 0 ≤ (q 0 ^ 2 ^ (j + 1) * q (2 ^ (j + 1))) * q 0 := by
          calc (q 1 ^ 2 ^ (j + 1) * q 0) * q 0 = (q 1 ^ 2 ^ j * q 0) ^ 2 := by ring
            _ ≤ (q 0 ^ 2 ^ j * q (2 ^ j)) ^ 2 := h2
            _ = q 0 ^ 2 ^ (j + 1) * q (2 ^ j) ^ 2 := by ring
            _ ≤ q 0 ^ 2 ^ (j + 1) * (q 0 * q (2 * 2 ^ j)) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = (q 0 ^ 2 ^ (j + 1) * q (2 ^ (j + 1))) * q 0 := by rw [pow_succ' 2 j]; ring
        exact le_of_mul_le_mul_right h4 h0
    by_contra hlt
    have h1 : 1 < q 1 / q 0 := by rw [one_lt_div h0]; exact not_le.mp hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / q 0) h1
    have hj := hind n
    have hle : (q 1 / q 0) ^ n ≤ (q 1 / q 0) ^ 2 ^ n :=
      pow_le_pow_right₀ h1.le (Nat.lt_two_pow_self).le
    have h5 : (q 1 / q 0) ^ 2 ^ n ≤ M / q 0 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) h0]
      calc q 1 ^ 2 ^ n * q 0 ≤ q 0 ^ 2 ^ n * q (2 ^ n) := hj
        _ ≤ q 0 ^ 2 ^ n * M := mul_le_mul_of_nonneg_left (hM _) (by positivity)
        _ = M * q 0 ^ 2 ^ n := mul_comm _ _
    linarith
  · have h := hcs 1
    rw [← h0, zero_mul] at h
    have : q 1 = 0 := by nlinarith [hq 1]
    rw [this, ← h0]

/-- **The shift is a contraction**: `B(θF, θF) ≤ B(F, F)` (05:278). -/
theorem B_theta_le (hP : Murp.Props μ) {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) :
    Murp.B μ (Murp.theta F) (Murp.theta F) ≤ Murp.B μ F F := by
  obtain ⟨M, hM⟩ := iter_bounded (μ := μ) hF
  have := real_contraction (fun n => Murp.B μ (Murp.theta^[n] F) (Murp.theta^[n] F))
    (fun n => (hP.2.2.2 _ (mem_iter hF n)).1) M hM fun m => by
      have e : Murp.B μ (Murp.theta^[m] F) (Murp.theta^[m] F) =
          Murp.B μ F (Murp.theta^[2 * m] F) := by
        rw [two_mul, Function.iterate_add_apply, B_iter hP m F hF _ (mem_iter hF m)]
      rw [e]
      exact cs_B hP hF (mem_iter hF _)
  simpa using this

/-- `B₁(F, F) ≤ B(F, F)` (the transfer form is at most the reflection form). -/
theorem B1_le (hP : Murp.Props μ) {F : Field ℤ (SU N) → ℝ} (hF : F ∈ positiveAlgebra N) :
    Murp.B1 μ F F ≤ Murp.B μ F F := by
  have e : Murp.B1 μ F F = Murp.B μ (Murp.theta F) F := (hP.2.1 F hF F hF).2.2.1
  have h1 := cs_B hP (mem_theta hF) hF
  have h2 := B_theta_le hP hF
  have h0 := (hP.2.2.2 F hF).1
  have h3 : Murp.B μ (Murp.theta F) F ^ 2 ≤ Murp.B μ F F ^ 2 :=
    h1.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right h2 h0)
  rw [e]
  exact abs_le_of_sq_le_sq' h3 h0 |>.2

end YMFlow.M2.Proofs.XiSpectral
