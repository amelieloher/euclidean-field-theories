module

public import SigmaModel.Proofs.Count.Contract.JetReadout
public import SigmaModel.Proofs.Bg.Complex.Basic.CauchyDisc

/-! # CountContract (L6965–L6971, L7030–L7040)
Independent scalar tests of the output jets and cover values reduce the estimate
to the weighted Cauchy bound on the real segment. -/

public section

open scoped ENNReal

namespace SigmaModel
namespace CountContractReadout

private theorem cauchy_read {ι : Type} {Y : ι → Type} [∀ k, Nonempty (Y k)]
    (f : ℂ → ∀ k, Y k → ℂ) (w : ι → ℝ) (R B : ℝ) (hR : 0 < R) (hB : 0 ≤ B)
    (hw : ∀ k, 0 ≤ w k)
    (hh : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k y,
      DiffContOnCl ℂ (fun z => f z k y) (Metric.ball (t : ℂ) R))
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (t : ℂ) R,
      (∑' k, ENNReal.ofReal (w k) * ⨆ y, ‖f z k y‖ₑ) ≤ ENNReal.ofReal B) :
    (∑' k, ENNReal.ofReal (w k) * ⨆ y, ‖f 1 k y - f 0 k y‖ₑ) ≤
      ENNReal.ofReal (B / R) := by
  classical
  have hb' t (ht : t ∈ Set.Icc (0 : ℝ) 1) z (hz : z ∈ Metric.sphere (t : ℂ) R)
      (A : Finset ι) (y : ∀ k : A, Y k) :
      ∑ k : A, w k * ‖f z k (y k)‖ ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun k : A =>
      w k * ‖f z k (y k)‖) fun k _ => mul_nonneg (hw k) (norm_nonneg _)]
    calc
      _ ≤ ∑ k : A, ENNReal.ofReal (w k) * ⨆ y, ‖f z k y‖ₑ := by
        apply Finset.sum_le_sum
        intro k _
        rw [ENNReal.ofReal_mul (hw k), ofReal_norm]
        exact mul_le_mul' le_rfl (le_iSup (fun y => ‖f z k y‖ₑ) (y k))
      _ ≤ ENNReal.ofReal B := by
        rw [Finset.sum_coe_sort A (fun k => ENNReal.ofReal (w k) * ⨆ y, ‖f z k y‖ₑ)]
        exact (ENNReal.sum_le_tsum A).trans (hb t ht z hz)
  obtain ⟨hd, hs, hc⟩ := Bg.CauchyDisc.proof Y f w (Set.Icc 0 1) R B
    (convex_Icc _ _) hR hB hw hh hb' 0 (by simp) 1 (by simp)
  simp only [Complex.ofReal_zero, Complex.ofReal_one, sub_zero, abs_one, mul_one] at hd hs hc
  let v (k : ι) := sSup (Set.range (fun y : Y k => w k * ‖f 1 k y - f 0 k y‖))
  have hv (k : ι) : 0 ≤ v k := by
    let y := Classical.choice (inferInstance : Nonempty (Y k))
    exact (mul_nonneg (hw k) (norm_nonneg _)).trans (le_csSup (hd k) ⟨y, rfl⟩)
  calc
    _ ≤ ∑' k, ENNReal.ofReal (v k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [ENNReal.mul_iSup]
      apply iSup_le
      intro y
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (hw k)]
      exact ENNReal.ofReal_le_ofReal (le_csSup (hd k) ⟨y, rfl⟩)
    _ = ENNReal.ofReal (∑' k, v k) := (ENNReal.ofReal_tsum_of_nonneg hv hs).symm
    _ ≤ ENNReal.ofReal (B / R) := ENNReal.ofReal_le_ofReal hc

private theorem jet_finite_of_norm_finite {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (r M : ℕ) (u p : ℝ) (F : TermFamily ℂ n G)
    (h : CountRemainder.smoothNorm T r M u p F < ∞)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) :
    CountRemainder.jet T r u o E (F o P E) < ∞ := by
  have hterm : ENNReal.ofReal (Real.exp (p * T.load M P)) *
      CountRemainder.jet T r u o E (F o P E) ≤ CountRemainder.smoothNorm T r M u p F :=
    (ENNReal.le_tsum (f := fun k : Finset G × Finset (EdgeOf G) =>
      ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
      CountRemainder.jet T r u o k.2 (F o k.1 k.2)) (P, E)).trans (by
        unfold CountRemainder.smoothNorm
        exact le_iSup (fun o => ∑' k : Finset G × Finset (EdgeOf G),
          ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
          CountRemainder.jet T r u o k.2 (F o k.1 k.2)) o)
  by_contra! ht
  have he : CountRemainder.jet T r u o E (F o P E) = ∞ := top_le_iff.mp ht
  rw [he, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))] at hterm
  exact h.not_ge hterm

private theorem smooth_read_sum {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (r M : ℕ) (u p : ℝ) (F : TermFamily ℂ n G) (o : G) :
    (∑' k : (Finset G × Finset (EdgeOf G)) × Fin (r + 1),
      ENNReal.ofReal (Real.exp (p * T.load M k.1.1)) *
        ⨆ y, ‖jetRead T r u o k.1.2 (F o k.1.1 k.1.2) k.2 y‖ₑ) =
    ∑' k : Finset G × Finset (EdgeOf G),
      ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
        ∑ m : Fin (r + 1), ⨆ y, ‖jetRead T r u o k.2 (F o k.1 k.2) m y‖ₑ := by
  rw [ENNReal.tsum_prod (f := fun (k : Finset G × Finset (EdgeOf G)) (m : Fin (r + 1)) =>
    ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
      ⨆ y, ‖jetRead T r u o k.2 (F o k.1 k.2) m y‖ₑ)]
  apply tsum_congr
  intro k
  rw [tsum_fintype, Finset.mul_sum]

private theorem smooth_cauchy {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (r M : ℕ) (u p : ℝ) (f : ℂ → TermFamily ℂ n G)
    (R B : ℝ) (hR : 0 < R) (hB : 0 ≤ B)
    (hh : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ o P E q,
      (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m ≤ r, ∀ A : Fin m → G → Skew n,
      DiffContOnCl ℂ (fun z => iteratedFDeriv ℝ m
        (fun v => f z o P E (rotateSpins A v q)) 0 (fun j => Pi.single j 1))
        (Metric.ball (t : ℂ) R))
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (t : ℂ) R,
      CountRemainder.smoothNorm T r M u p (f z) ≤ ENNReal.ofReal B)
    (hsm : ∀ z ∈ ({0, 1} : Set ℂ), ∀ o P E q,
      (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun v => f z o P E (rotateSpins A v q)) 0)
    (hfin : ∀ z ∈ ({0, 1} : Set ℂ),
      CountRemainder.smoothNorm T r M u p (f z) < ∞) :
    CountRemainder.smoothNorm T r M u p (f 1 - f 0) ≤ ENNReal.ofReal (B / R) := by
  classical
  unfold CountRemainder.smoothNorm
  apply iSup_le
  intro o
  let I := (Finset G × Finset (EdgeOf G)) × Fin (r + 1)
  let Y (k : I) := Option (JetTest (n := n) T u o k.1.2 k.2.val)
  let read (z : ℂ) (k : I) (y : Y k) := jetRead T r u o k.1.2 (f z o k.1.1 k.1.2) k.2 y
  let w (k : I) := Real.exp (p * T.load M k.1.1)
  have hc := cauchy_read read w R B hR hB (fun _ => Real.exp_nonneg _) ?_ ?_
  · have hread (k : I) (y : Y k) :
        read 1 k y - read 0 k y = jetRead T r u o k.1.2
          ((f 1 - f 0) o k.1.1 k.1.2) k.2 y := by
      exact (jetRead_sub _ _ (hsm 1 (by simp) o k.1.1 k.1.2)
        (hsm 0 (by simp) o k.1.1 k.1.2) k.2 y).symm
    simp only [hread] at hc
    change (∑' k : I, ENNReal.ofReal (Real.exp (p * T.load M k.1.1)) *
      ⨆ y, ‖jetRead T r u o k.1.2 ((f 1 - f 0) o k.1.1 k.1.2) k.2 y‖ₑ) ≤ _ at hc
    rw [smooth_read_sum] at hc
    refine le_trans (ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl ?_) hc
    apply jet_le_jetRead_sum
    exact jet_sub_finite _ _ (hsm 1 (by simp) o k.1 k.2) (hsm 0 (by simp) o k.1 k.2)
      (jet_finite_of_norm_finite T r M u p _ (hfin 1 (by simp)) o k.1 k.2)
      (jet_finite_of_norm_finite T r M u p _ (hfin 0 (by simp)) o k.1 k.2)
  · intro t ht k y
    by_cases he : ∀ j : Fin (r + 1), Nonempty (JetTest (n := n) T u o k.1.2 j.val)
    · cases y with
      | none => simpa [read, jetRead, he] using
          (diffContOnCl_const (c := (0 : ℂ)) (s := Metric.ball (t : ℂ) R))
      | some y =>
        simpa [read, jetRead, he, jetValue] using
          hh t ht o k.1.1 k.1.2 y.val.1 y.property.1 k.2.val
            (Nat.le_of_lt_succ k.2.isLt) y.val.2
    · simpa [read, jetRead, he] using
        (diffContOnCl_const (c := (0 : ℂ)) (s := Metric.ball (t : ℂ) R))
  · intro t ht z hz
    change (∑' k : I, ENNReal.ofReal (Real.exp (p * T.load M k.1.1)) *
      ⨆ y, ‖jetRead T r u o k.1.2 (f z o k.1.1 k.1.2) k.2 y‖ₑ) ≤ _
    rw [smooth_read_sum]
    refine (ENNReal.tsum_le_tsum (fun k : Finset G × Finset (EdgeOf G) =>
      mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp (p * T.load M k.1))))
        (jetRead_sum_le_jet T r u o k.2 (f z o k.1 k.2)))).trans ?_
    refine le_trans ?_ (hb t ht z hz)
    unfold CountRemainder.smoothNorm
    exact le_iSup (fun o => ∑' k : Finset G × Finset (EdgeOf G),
      ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
      CountRemainder.jet T r u o k.2 (f z o k.1 k.2)) o

private theorem cover_cauchy {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (M : ℕ) (p : ℝ) (f : ℂ → WeightFamily ℂ n G)
    (R B : ℝ) (hR : 0 < R) (hB : 0 ≤ B)
    (hh : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ P E q,
      DiffContOnCl ℂ (fun z => f z P E q) (Metric.ball (t : ℂ) R))
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (t : ℂ) R,
      CountRemainder.coverNorm T M p (f z) ≤ ENNReal.ofReal B) :
    CountRemainder.coverNorm T M p (f 1 - f 0) ≤ ENNReal.ofReal (B / R) := by
  classical
  unfold CountRemainder.coverNorm
  apply iSup_le
  intro x
  let I := Finset G × Finset (EdgeOf G)
  let Y (_ : I) := Option (Config G n)
  let read (z : ℂ) (k : I) (y : Y k) := y.elim 0 (f z k.1 k.2)
  let w (k : I) := if x ∈ k.1 then Real.exp (p * T.load M k.1) else 0
  have hw (k : I) : 0 ≤ w k := by unfold w; split_ifs <;> positivity
  have heq (z : ℂ) (k : I) :
      (ENNReal.ofReal (w k) * ⨆ y, ‖read z k y‖ₑ) =
        if x ∈ k.1 then ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
          ⨆ q, ‖f z k.1 k.2 q‖ₑ else 0 := by
    have hs : (⨆ y : Option (Config G n), ‖y.elim 0 (f z k.1 k.2)‖ₑ) =
        ⨆ q, ‖f z k.1 k.2 q‖ₑ := by
      rw [iSup_option]
      simp
    change ENNReal.ofReal (w k) *
      (⨆ y : Option (Config G n), ‖y.elim 0 (f z k.1 k.2)‖ₑ) = _
    rw [hs]
    by_cases hk : x ∈ k.1 <;> simp [w, hk]
  have hc := cauchy_read read w R B hR hB hw ?_ ?_
  · refine le_trans (ENNReal.tsum_le_tsum fun k => ?_) hc
    by_cases hk : x ∈ k.1
    · rw [ite_eq_left hk, show w k = Real.exp (p * T.load M k.1) by simp [w, hk]]
      apply mul_le_mul' le_rfl
      apply iSup_le
      intro q
      exact le_iSup (fun y => ‖read 1 k y - read 0 k y‖ₑ) (some q)
    · simp [hk]
  · intro t ht k y
    cases y with
    | none => exact diffContOnCl_const
    | some q => exact hh t ht k.1 k.2 q
  · intro t ht z hz
    simp only [heq]
    refine le_trans ?_ (hb t ht z hz)
    unfold CountRemainder.coverNorm
    exact le_iSup (fun x => ∑' k : I,
      if x ∈ k.1 then ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
        ⨆ q, ‖f z k.1 k.2 q‖ₑ else 0) x

private theorem norm_le_iff {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (r M : ℕ) (u p δ ω : ℝ) (a : CountRemainder n G)
    (hδ : 0 < δ) (hω : 0 < ω) (C : ℝ≥0∞) :
    a.norm T r M u p δ ω ≤ C ↔
      CountRemainder.smoothNorm Periods.plane r M u p a.bulkSmooth ≤ C * ENNReal.ofReal δ ∧
      CountRemainder.smoothNorm T r M u p a.foldedSmooth ≤ C * ENNReal.ofReal δ ∧
      CountRemainder.smoothNorm T r M u p a.periodSmooth ≤ C * ENNReal.ofReal δ ∧
      CountRemainder.coverNorm Periods.plane M p a.bulkCover ≤ C * ENNReal.ofReal ω ∧
      CountRemainder.coverNorm T M p a.foldedCover ≤ C * ENNReal.ofReal ω ∧
      CountRemainder.coverNorm T M p a.periodCover ≤ C * ENNReal.ofReal ω := by
  unfold CountRemainder.norm
  simp only [max_le_iff, ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
    ENNReal.ofReal_ne_top, ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hω))
    ENNReal.ofReal_ne_top]
  tauto

private theorem scale_cauchy (d R : ℝ) (hR : 0 < R) :
    ENNReal.ofReal (1 / 2 / R) * ENNReal.ofReal d = ENNReal.ofReal (d / 2 / R) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem norm_cauchy {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (M : ℕ) (u δ ω : ℝ) (f : ℂ → CountRemainder n G)
    (hδ : 0 < δ) (hω : 0 < ω) (R : ℝ) (hR : 0 < R)
    (hh : ∀ t ∈ Set.Icc (0 : ℝ) 1, CountRemainder.Holomorphic T u 7 f
      (Metric.ball (t : ℂ) R))
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (t : ℂ) R,
      (f z).norm T 7 M u 64 δ ω ≤ ENNReal.ofReal (1 / 2))
    (hs : ∀ z ∈ ({0, 1} : Set ℂ), (f z).IsSmooth T 7 u)
    (he : ∀ z ∈ ({0, 1} : Set ℂ), (f z).norm T 7 M u 64 δ ω ≤ ENNReal.ofReal (1 / 2)) :
    (f 1 - f 0).norm T 7 M u 64 δ ω ≤ ENNReal.ofReal (1 / 2 / R) := by
  have hδeq : ENNReal.ofReal (1 / 2) * ENNReal.ofReal δ = ENNReal.ofReal (δ / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hωeq : ENNReal.ofReal (1 / 2) * ENNReal.ofReal ω = ENNReal.ofReal (ω / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hb' t ht z hz := (norm_le_iff T 7 M u 64 δ ω (f z) hδ hω _).mp (hb t ht z hz)
  have he' z hz := (norm_le_iff T 7 M u 64 δ ω (f z) hδ hω _).mp (he z hz)
  simp only [hδeq, hωeq] at hb' he'
  rw [norm_le_iff T 7 M u 64 δ ω _ hδ hω, scale_cauchy δ R hR,
    scale_cauchy ω R hR]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact smooth_cauchy Periods.plane 7 M u 64 (fun z => (f z).bulkSmooth)
      R (δ / 2) hR (by positivity) (fun t ht => (hh t ht).2.1)
      (fun t ht z hz => (hb' t ht z hz).1)
      (fun z hz => (hs z hz).2)
      (fun z hz => (he' z hz).1.trans_lt ENNReal.ofReal_lt_top)
  · exact smooth_cauchy T 7 M u 64 (fun z => (f z).foldedSmooth)
      R (δ / 2) hR (by positivity) (fun t ht => (hh t ht).1 true)
      (fun t ht z hz => (hb' t ht z hz).2.1)
      (fun z hz o P E q hq m A => ((hs z hz).1 o P E q hq m A).1)
      (fun z hz => (he' z hz).2.1.trans_lt ENNReal.ofReal_lt_top)
  · exact smooth_cauchy T 7 M u 64 (fun z => (f z).periodSmooth)
      R (δ / 2) hR (by positivity) (fun t ht => (hh t ht).1 false)
      (fun t ht z hz => (hb' t ht z hz).2.2.1)
      (fun z hz o P E q hq m A => ((hs z hz).1 o P E q hq m A).2)
      (fun z hz => (he' z hz).2.2.1.trans_lt ENNReal.ofReal_lt_top)
  · exact cover_cauchy Periods.plane M 64 (fun z => (f z).bulkCover)
      R (ω / 2) hR (by positivity) (fun t ht => (hh t ht).2.2.2)
      (fun t ht z hz => (hb' t ht z hz).2.2.2.1)
  · exact cover_cauchy T M 64 (fun z => (f z).foldedCover)
      R (ω / 2) hR (by positivity) (fun t ht P J q => ((hh t ht).2.2.1 P J q).1)
      (fun t ht z hz => (hb' t ht z hz).2.2.2.2.1)
  · exact cover_cauchy T M 64 (fun z => (f z).periodCover)
      R (ω / 2) hR (by positivity) (fun t ht P J q => ((hh t ht).2.2.1 P J q).2)
      (fun t ht z hz => (hb' t ht z hz).2.2.2.2.2)

private theorem line_zero {n : ℕ} {G : Type} [AddCommGroup G]
    (a b : CountRemainder n G) : a.line (b - a) 0 = a := by
  cases a
  cases b
  simp [CountRemainder.line]

private theorem line_one {n : ℕ} {G : Type} [AddCommGroup G]
    (a b : CountRemainder n G) : a.line (b - a) 1 = b := by
  cases a with
  | mk a₁ a₂ a₃ a₄ a₅ a₆ =>
    cases b with
    | mk b₁ b₂ b₃ b₄ b₅ b₆ =>
      change CountRemainder.mk (a₁ + (1 : ℂ) • (b₁ - a₁))
        (a₂ + (1 : ℂ) • (b₂ - a₂)) (a₃ + (1 : ℂ) • (b₃ - a₃))
        (a₄ + (1 : ℂ) • (b₄ - a₄)) (a₅ + (1 : ℂ) • (b₅ - a₅))
        (a₆ + (1 : ℂ) • (b₆ - a₆)) = CountRemainder.mk b₁ b₂ b₃ b₄ b₅ b₆
      simp

private theorem endpoint_bound {f : ℂ → ℝ≥0∞} {d : ℝ≥0∞} (R : ℝ)
    (hR : 0 < R) (hRd : ENNReal.ofReal R * d ≤ 1)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r > 0, ENNReal.ofReal r * d ≤ 1 →
      ∀ z ∈ Metric.sphere (t : ℂ) r, f z ≤ ENNReal.ofReal (1 / 2)) :
    ∀ z ∈ ({0, 1} : Set ℂ), f z ≤ ENNReal.ofReal (1 / 2) := by
  let r := min R 1
  have hr : 0 < r := lt_min hR zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrd : ENNReal.ofReal r * d ≤ 1 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left R 1)) le_rfl).trans hRd
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · refine h r ⟨hr.le, hr1⟩ r hr hrd 0 ?_
    rw [Metric.mem_sphere, Complex.dist_eq, ← Complex.ofReal_zero, ← Complex.ofReal_sub,
      Complex.norm_real]
    simp [abs_of_nonneg hr.le]
  · refine h (1 - r) ⟨sub_nonneg.mpr hr1, by linarith⟩ r hr hrd 1 ?_
    rw [Metric.mem_sphere, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real]
    simp [abs_of_nonneg hr.le]

private theorem radius_bound {C d : ℝ≥0∞} (hd : d < ∞)
    (h : ∀ R > 0, ENNReal.ofReal R * d ≤ 1 → C ≤ ENNReal.ofReal (1 / 2 / R)) :
    C ≤ ENNReal.ofReal (1 / 2) * d := by
  by_cases hz : d = 0
  · rw [hz, mul_zero]
    have h' R (hR : 0 < R) := h R hR (by simp [hz])
    have hc : C < ∞ := (h' 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
    by_contra! hC
    have hCp : 0 < C.toReal := ENNReal.toReal_pos (ne_of_gt hC) hc.ne
    have hb := h' C.toReal⁻¹ (inv_pos.mpr hCp)
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (by positivity)] at ht
    rw [div_inv_eq_mul] at ht
    linarith
  · have hd' : 0 < d.toReal := ENNReal.toReal_pos hz hd.ne
    have HR : ENNReal.ofReal d.toReal⁻¹ * d ≤ 1 := by
      rw [← ENNReal.ofReal_toReal hd.ne, ← ENNReal.ofReal_mul (by positivity)]
      simp [hd'.ne']
    specialize h d.toReal⁻¹ (inv_pos.mpr hd') HR
    rw [div_inv_eq_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hd.ne] at h
    exact h

end CountContractReadout

theorem CountContract.proof : CountContract.Stmt := by
  intro n G G' _ _ U U' s i hpos a b F
  dsimp only
  intro hdist ha hb h
  have hδ : 0 < s.δ (i + 1) := (hpos (i + 1) (by simp)).1
  have hω : 0 < s.ω (i + 1) := (hpos (i + 1) (by simp)).2
  let f := fun z : ℂ => F (a.line (b - a) z)
  have h0 : f 0 = F a := congrArg F (CountContractReadout.line_zero a b)
  have h1 : f 1 = F b := congrArg F (CountContractReadout.line_one a b)
  apply CountContractReadout.radius_bound hdist
  intro R hR hRd
  rw [← h0, ← h1]
  refine CountContractReadout.norm_cauchy U' (s.M (i + 1)) (s.u (i + 1))
    (s.δ (i + 1)) (s.ω (i + 1)) f hδ hω R hR
    (fun t ht => (h t ht R hR hRd).1) (fun t ht => (h t ht R hR hRd).2) ?_ ?_
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · rw [h0]
      exact ha
    · rw [h1]
      exact hb
  · exact CountContractReadout.endpoint_bound R hR hRd (fun t ht r hr hrd =>
      (h t ht r hr hrd).2)

end SigmaModel
