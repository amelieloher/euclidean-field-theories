module

public import SigmaModel.Proofs.Cal.ReverseMGF.Residual

/-!
# Concentration of window sums under the residual field, for `CalReverseMGF` (P2:L4756–4777)

The blocks are revealed one at a time. The increments are sums of exponentials of the distances
to the windows, so the sum of their squares is a multiple of the number of windows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalReverseMGF

open Compact Cal

variable {g : Grid} {n : ℕ}

/-- The variance proxy per window of the sum of window functions under the residual field. -/
noncomputable def residualConstant (L N mult : ℕ) (E v κ c₀ K₁ : ℝ) : ℝ :=
  (windowFactor L N E v κ K₁)^2 * mult * N * (4 / windowRate v c₀)^4 / 8

/-- The squares of the increments of the revelation add up to a multiple of the number of
windows. -/
theorem sum_sq_increments_le {m N mult : ℕ} (A : Fin m → Finset g.Y)
    (hA : ∀ a, (A a).Nonempty) (hAN : ∀ a, (A a).card ≤ N)
    (hmult : ∀ z, (Finset.univ.filter fun a => z ∈ A a).card ≤ mult)
    {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hr1 : r < 1) :
    ∑ y : g.Y, (∑ a, M * Real.exp (-r * blockDist (A a) (hA a) y))^2 ≤
      (M * mult * (4/r)^2) * (M * N * (4/r)^2) * m := by
  classical
  have hle : ∀ a y, Real.exp (-r * blockDist (A a) (hA a) y) ≤
      ∑ z ∈ A a, Real.exp (-r * siteDist z y) := by
    intro a y
    obtain ⟨z, hz, h⟩ := Finset.exists_mem_eq_inf' (hA a) fun z => siteDist z y
    unfold blockDist
    rw [h]
    exact Finset.single_le_sum (f := fun z => Real.exp (-r * siteDist z y))
      (fun _ _ => (Real.exp_pos _).le) hz
  have hsum : ∀ z : g.Y, ∑ y : g.Y, Real.exp (-r * siteDist z y) ≤ (4/r)^2 := fun z =>
    CompactBondWeightSum.sum_exp_siteDist_le hr hr1 z
  have hcol : ∀ y, ∑ a, M * Real.exp (-r * blockDist (A a) (hA a) y) ≤ M * mult * (4/r)^2 := by
    intro y
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM
    refine (Finset.sum_le_sum fun a _ => hle a y).trans ?_
    have hswap : ∑ a, ∑ z ∈ A a, Real.exp (-r * siteDist z y) =
        ∑ z : g.Y, ((Finset.univ.filter fun a => z ∈ A a).card : ℝ) *
          Real.exp (-r * siteDist z y) := by
      have h1 : ∀ a, ∑ z ∈ A a, Real.exp (-r * siteDist z y) =
          ∑ z : g.Y, if z ∈ A a then Real.exp (-r * siteDist z y) else 0 := fun a => by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      simp only [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hcomm : ∀ z : g.Y, siteDist z y = siteDist y z := fun z =>
      Bg.PathGeometry.dist_comm _ _
    calc _ ≤ ∑ z : g.Y, (mult : ℝ) * Real.exp (-r * siteDist z y) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
            (by exact_mod_cast hmult z) (Real.exp_pos _).le
      _ = (mult : ℝ) * ∑ z : g.Y, Real.exp (-r * siteDist y z) := by
          rw [Finset.mul_sum]; simp only [hcomm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum y) (Nat.cast_nonneg _)
  have hrow : ∀ a, ∑ y : g.Y, M * Real.exp (-r * blockDist (A a) (hA a) y) ≤
      M * N * (4/r)^2 := by
    intro a
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM
    refine (Finset.sum_le_sum fun y _ => hle a y).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul (A a) _ ((4/r)^2) fun z _ => hsum z).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hAN a) (sq_nonneg _)
  have h := sum_sq_sum_le (fun a y => M * Real.exp (-r * blockDist (A a) (hA a) y))
    (fun _ _ => mul_nonneg hM (Real.exp_pos _).le) (M * mult * (4/r)^2) (M * N * (4/r)^2)
    (by positivity) hcol hrow
  simpa only [Fintype.card_fin] using h

/-- Exponential moments of a sum of window functions under a pinned field law. -/
theorem integral_exp_residual_le {ν : Measure (Config g.X n)} [IsProbabilityMeasure ν]
    {c : Config g.X n} {σ κ c₀ : ℝ} (p : Pinning ν c σ κ c₀) (hg : g.Legal) (hκ : 0 ≤ κ)
    (hc₀ : 0 < c₀) {E v K₁ : ℝ} (hE : 0 ≤ E) (hv : 0 < v) (hK₁ : 0 ≤ K₁)
    (hsq : ∀ δ : ℕ, 1 ≤ δ → ((δ : ℝ)+1)^2 ≤ K₁ * Real.exp (c₀/4*δ))
    {m N mult : ℕ} (A : Fin m → Finset g.Y) (hA : ∀ a, (A a).Nonempty)
    (hAN : ∀ a, (A a).card ≤ N)
    (hmult : ∀ z, (Finset.univ.filter fun a => z ∈ A a).card ≤ mult)
    (f : Fin m → Config g.X n → ℝ) (hf : ∀ a, Measurable (f a)) (hf1 : ∀ a q, abs (f a q) ≤ 1)
    (hloc : ∀ (a : Fin m) (l : ℕ) (q q' : Config g.X n), Admissible c σ q → Admissible c σ q' →
      (∀ x, g.index x ∈ Compact.neighbourhood (A a) l → q x = q' x) →
      abs (f a q - f a q') ≤ E * (A a).card * Real.exp (-v*l))
    (t : ℝ) :
    ∫ q, Real.exp (t*((∑ a, f a q) - ∫ q', ∑ a, f a q' ∂ν)) ∂ν ≤
      Real.exp (t^2 * residualConstant g.L N mult E v κ c₀ K₁ * m) := by
  classical
  have hmk := p.markov
  let F : Config g.X n → ℝ := fun q => ∑ a, f a q
  have hFm : Measurable F := Finset.measurable_sum _ fun a _ => hf a
  have hFb : ∀ q, abs (F q) ≤ m := fun q => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum fun a _ => hf1 a q).trans (by simp)
  set cst := ∫ q', F q' ∂ν with hcst
  let G : ∀ B : Finset g.Y, Config (fixedSites g B) n → ℝ :=
    fun B a => ∫ q, F q ∂p.kernel B a
  set M := windowFactor g.L N E v κ K₁ with hMdef
  set r := windowRate v c₀ with hrdef
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hr1 : r < 1 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  have hM : 0 ≤ M := by
    have h1 : 0 ≤ 2*E*N*Real.exp (v/2) := by positivity
    have h2 : 0 ≤ 2*κ*(g.L+1 : ℝ)^2*N*K₁ := by positivity
    rw [hMdef]; unfold windowFactor; linarith
  let d : g.Y → ℝ := fun y => ∑ a, M * Real.exp (-r * blockDist (A a) (hA a) y)
  have hosc : ∀ (B : Finset g.Y) (y : g.Y)
      (a a' : Config (fixedSites g (B.erase y)) n), AdmissibleAt (B.erase y) c σ a →
      AdmissibleAt (B.erase y) c σ a' →
      (∀ x : fixedSites g (B.erase y), g.index x.val ∉ B → a x = a' x) →
      abs (G (B.erase y) a - G (B.erase y) a') ≤ d y := by
    intro B y a a' ha ha' hag
    have hint : ∀ (b) (i : Fin m), Integrable (f i) (p.kernel (B.erase y) b) := fun b i =>
      Integrable.of_bound (hf i).aestronglyMeasurable 1
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hf1 i q)
    have hG : ∀ b, G (B.erase y) b = ∑ i, ∫ q, f i q ∂p.kernel (B.erase y) b := fun b =>
      integral_finsetSum _ fun i _ => hint b i
    rw [hG, hG, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact abs_window_change_le p hg hκ hc₀ hE hv hK₁ hsq (A i) (hA i) (hAN i) (f i) (hf i)
      (hf1 i) (hloc i) B y a a' ha ha' hag
  have hadm : ∀ B : Finset g.Y, ∀ᵐ a ∂ν.map (fixedRead B), AdmissibleAt B c σ a := by
    intro B
    refine (ae_map_iff (measurable_fixedRead B).aemeasurable ?_).mpr ?_
    · have hcl : IsClosed {a : Config (fixedSites g B) n | AdmissibleAt B c σ a} := by
        simp only [AdmissibleAt, Set.ofPred_forall]
        refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
        exact ((continuous_subtype_val.comp (continuous_apply x)).sub continuous_const).norm
      exact hcl.measurableSet
    · filter_upwards [p.law] with q hq x
      exact hq x.val
  have hstep : ∀ (B : Finset g.Y) (y : g.Y) (t : ℝ),
      ∫ q, Real.exp (t*(G (B.erase y) (fixedRead (B.erase y) q) - cst)) ∂ν ≤
        Real.exp (t^2*(d y)^2/8) * ∫ q, Real.exp (t*(G B (fixedRead B q) - cst)) ∂ν := by
    intro B y t
    have hsub : ∀ x : g.X, x ∈ fixedSites g B → x ∈ fixedSites g (B.erase y) := fun x hx =>
      mem_fixedSites.mpr fun h => mem_fixedSites.mp hx (Finset.mem_of_mem_erase h)
    refine integral_exp_reveal_step ν (fixedRead B) (fixedRead (B.erase y))
      (fun a x => a ⟨x.val, hsub x.val x.2⟩) (measurable_fixedRead B)
      (measurable_fixedRead _)
      (Measurable.of_eval fun x : fixedSites g B => measurable_pi_apply _)
      (fun q => rfl) (p.kernel B) (p.kernel (B.erase y)) (p.dis B) (p.dis _) F hFm m hFb (d y)
      ?_ cst t
    filter_upwards [hadm B] with a ha
    let W : Set ℝ := {u | ∃ a' : Config (fixedSites g (B.erase y)) n,
      AdmissibleAt (B.erase y) c σ a' ∧
      (∀ (x : fixedSites g (B.erase y)) (h : g.index x.val ∉ B),
        a' x = a ⟨x.val, mem_fixedSites.mpr h⟩) ∧ u = G (B.erase y) a'}
    have hbdd : BddBelow W := by
      refine ⟨-(m : ℝ), fun u ⟨a', _, _, hu⟩ => ?_⟩
      rw [hu]
      exact (abs_le.mp ((measurable_mean (p.kernel (B.erase y)) F hFm m hFb).2 a')).1
    refine ⟨sInf W, ?_⟩
    filter_upwards [p.support B a ha] with q hq
    have hmem : G (B.erase y) (fixedRead (B.erase y) q) ∈ W := by
      refine ⟨_, fun x => hq.2 x.val, fun x h => ?_, rfl⟩
      rw [← hq.1]
      rfl
    refine ⟨csInf_le hbdd hmem, ?_⟩
    have h : G (B.erase y) (fixedRead (B.erase y) q) - d y ≤ sInf W := by
      refine le_csInf ⟨_, hmem⟩ fun u ⟨a', ha', hag, hu⟩ => ?_
      have := hosc B y (fixedRead (B.erase y) q) a' (fun x => hq.2 x.val) ha' fun x hx => by
        rw [hag x hx, ← hq.1]
        rfl
      rw [hu]
      linarith [(abs_le.mp this).2]
    linarith
  have hbase : ∀ a, G Finset.univ a = cst := by
    intro a
    have : IsEmpty (fixedSites g (Finset.univ : Finset g.Y)) :=
      ⟨fun x => (mem_fixedSites.mp x.2) (Finset.mem_univ _)⟩
    have h := integral_disintegrate ν (fixedRead Finset.univ) (measurable_fixedRead _)
      (p.kernel Finset.univ) (p.dis _) (fun _ q => F q) (hFm.comp measurable_snd) m
      fun _ q => hFb q
    have hc : ∀ b, G Finset.univ b = G Finset.univ a := fun b => by
      rw [Subsingleton.elim b a]
    change cst = ∫ b, G Finset.univ b ∂ν.map (fixedRead Finset.univ) at h
    rw [h]
    simp only [hc, integral_const, probReal_univ, one_smul]
  have hind : ∀ S : Finset g.Y,
      ∫ q, Real.exp (t*(G (Finset.univ \ S) (fixedRead (Finset.univ \ S) q) - cst)) ∂ν ≤
        Real.exp (t^2/8 * ∑ y ∈ S, (d y)^2) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sdiff_empty]
      simp [hbase]
    | insert y S hy ih =>
      rw [Finset.sdiff_insert]
      refine (hstep (Finset.univ \ S) y t).trans ?_
      refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add, Finset.sum_insert hy]
      congr 1
      ring
  have hlast : ∫ q, Real.exp (t*(F q - cst)) ∂ν =
      ∫ q, Real.exp (t*(G ∅ (fixedRead ∅ q) - cst)) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [p.law] with q hq
    have h : G ∅ (fixedRead ∅ q) = F q := by
      have hae : ∀ᵐ q' ∂p.kernel ∅ (fixedRead ∅ q), F q' = F q := by
        filter_upwards [p.support ∅ (fixedRead ∅ q) fun x => hq x.val] with q' hq'
        have : q' = q := by
          funext x
          exact congrFun hq'.1 ⟨x, mem_fixedSites.mpr (Finset.notMem_empty _)⟩
        rw [this]
      change ∫ q', F q' ∂p.kernel ∅ (fixedRead ∅ q) = F q
      rw [integral_congr_ae hae]
      simp
    rw [h]
  have h := hind Finset.univ
  rw [Finset.sdiff_self] at h
  change ∫ q, Real.exp (t*(F q - cst)) ∂ν ≤ _
  rw [hlast]
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hs := sum_sq_increments_le A hA hAN hmult hM hr hr1
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans (le_of_eq ?_)
  unfold residualConstant
  rw [← hMdef, ← hrdef]
  ring

end SigmaModel.CalReverseMGF
