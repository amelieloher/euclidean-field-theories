module

public import YMFlow.M3.Proofs.FieldEnergyS.InsPi
public import YMFlow.M3.Proofs.FieldEnergyS.LocU
public import YMFlow.M3.Proofs.FieldEnergyS.PiT

/-!
# l.fieldenergy, Part B: the insertion of a field of linear growth into Taylor series on `ℤ⁴`

`jZ F u n` is the coefficient of `sⁿ`, `n ≤ 2`, of the insertion of `su` (coordinates on the labels) into the Taylor
series of `F` at `0`. For functions with localised derivatives (`JB`) it is the insertion `(n!)⁻¹Σ_{e_1..e_n}` of the
definitions (`tIns_eq`), and it obeys the product rule (`jZ_mul`) and the sum rules (`jZ_sum`, `jZ_tsum`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

/-! ## Lists -/

theorem cfT_dD (F : Field ℤ (Lie N) → ℝ) {n : ℕ} (ℓ : Fin n → FLab N) :
    YMFlow.Lib.Critical.cfT F n ℓ = YMFlow.Lib.Taylor.dD F 0 (List.ofFn fun r => Lib.Taylor.dirOf (ℓ r)) :=
  (YMFlow.Lib.Taylor.dD_ofFn_dirDeriv F 0 (fun r => (ℓ r).1) fun r => lieBasis N (ℓ r).2).symm

theorem cfT_l0 (F : Field ℤ (Lie N) → ℝ) : YMFlow.Lib.Critical.cfT F 0 ![] = YMFlow.Lib.Taylor.dD F 0 [] := by
  rw [cfT_dD]; rfl

theorem cfT_l1 (F : Field ℤ (Lie N) → ℝ) (a : FLab N) : YMFlow.Lib.Critical.cfT F 1 ![a] = YMFlow.Lib.Taylor.dD F 0 [Lib.Taylor.dirOf a] := by
  rw [cfT_dD]; rfl

theorem cfT_l2 (F : Field ℤ (Lie N) → ℝ) (a a' : FLab N) :
    YMFlow.Lib.Critical.cfT F 2 ![a, a'] = YMFlow.Lib.Taylor.dD F 0 [Lib.Taylor.dirOf a, Lib.Taylor.dirOf a'] := by
  rw [cfT_dD]; rfl

section Mul

variable {F G : Field ℤ (Lie N) → ℝ} (hF : SmoothSlicesAt 2 F 0) (hG : SmoothSlicesAt 2 G 0)
include hF hG

theorem cfT_mul0 : YMFlow.Lib.Critical.cfT (fun B => F B * G B) 0 ![] = YMFlow.Lib.Critical.cfT F 0 ![] * YMFlow.Lib.Critical.cfT G 0 ![] := by
  simp only [cfT_l0]
  rw [YMFlow.Lib.Taylor.dD_mul F G [] 0 (smL_of _ _ (fun k es Ys => (hF k es Ys).of_le (by simp)) _)
    (smL_of _ _ (fun k es Ys => (hG k es Ys).of_le (by simp)) _)]
  simp [YMFlow.Lib.Graphs.split]

theorem cfT_mul1 (a : FLab N) : YMFlow.Lib.Critical.cfT (fun B => F B * G B) 1 ![a] =
    YMFlow.Lib.Critical.cfT F 1 ![a] * YMFlow.Lib.Critical.cfT G 0 ![] + YMFlow.Lib.Critical.cfT F 0 ![] * YMFlow.Lib.Critical.cfT G 1 ![a] := by
  simp only [cfT_l0, cfT_l1]
  rw [YMFlow.Lib.Taylor.dD_mul F G [Lib.Taylor.dirOf a] 0 (smL_of _ _ (fun k es Ys => (hF k es Ys).of_le (by simp)) _)
    (smL_of _ _ (fun k es Ys => (hG k es Ys).of_le (by simp)) _)]
  simp [YMFlow.Lib.Graphs.split]

theorem cfT_mul2 (a a' : FLab N) : YMFlow.Lib.Critical.cfT (fun B => F B * G B) 2 ![a, a'] =
    YMFlow.Lib.Critical.cfT F 2 ![a, a'] * YMFlow.Lib.Critical.cfT G 0 ![] + YMFlow.Lib.Critical.cfT F 1 ![a] * YMFlow.Lib.Critical.cfT G 1 ![a'] + YMFlow.Lib.Critical.cfT F 1 ![a'] * YMFlow.Lib.Critical.cfT G 1 ![a] +
      YMFlow.Lib.Critical.cfT F 0 ![] * YMFlow.Lib.Critical.cfT G 2 ![a, a'] := by
  simp only [cfT_l0, cfT_l1, cfT_l2]
  rw [YMFlow.Lib.Taylor.dD_mul F G [Lib.Taylor.dirOf a, Lib.Taylor.dirOf a'] 0 (smL_of _ _ (fun k es Ys => (hF k es Ys).of_le (by simp)) _)
    (smL_of _ _ (fun k es Ys => (hG k es Ys).of_le (by simp)) _)]
  simp [YMFlow.Lib.Graphs.split]
  ring

end Mul

/-! ## Functions which admit the insertion -/

/-- `F` is twice differentiable at `0` along slices and the sums of the insertion of `u` converge absolutely. -/
structure SJ (F : Field ℤ (Lie N) → ℝ) (u : FLab N → ℝ) : Prop where
  sm : SmoothSlicesAt 2 F 0
  s1 : Summable fun ℓ => YMFlow.Lib.Critical.cfT F 1 ![ℓ] * u ℓ
  s2 : Summable fun p : FLab N × FLab N => YMFlow.Lib.Critical.cfT F 2 ![p.1, p.2] * (u p.1 * u p.2)

variable {F G : Field ℤ (Lie N) → ℝ} {u : FLab N → ℝ}

theorem SJ.cross (hF : SJ F u) (hG : SJ G u) :
    HasSum (fun p : FLab N × FLab N => YMFlow.Lib.Critical.cfT F 1 ![p.1] * YMFlow.Lib.Critical.cfT G 1 ![p.2] * (u p.1 * u p.2))
      ((∑' ℓ, YMFlow.Lib.Critical.cfT F 1 ![ℓ] * u ℓ) * ∑' ℓ, YMFlow.Lib.Critical.cfT G 1 ![ℓ] * u ℓ) := by
  have hs : Summable fun p : FLab N × FLab N => (YMFlow.Lib.Critical.cfT F 1 ![p.1] * u p.1) * (YMFlow.Lib.Critical.cfT G 1 ![p.2] * u p.2) :=
    summable_mul_of_summable_norm hF.s1.norm hG.s1.norm
  refine (HasSum.mul hF.s1.hasSum hG.s1.hasSum hs).congr_fun fun p => ?_
  ring

theorem SJ.cross' (hF : SJ F u) (hG : SJ G u) :
    HasSum (fun p : FLab N × FLab N => YMFlow.Lib.Critical.cfT F 1 ![p.2] * YMFlow.Lib.Critical.cfT G 1 ![p.1] * (u p.1 * u p.2))
      ((∑' ℓ, YMFlow.Lib.Critical.cfT F 1 ![ℓ] * u ℓ) * ∑' ℓ, YMFlow.Lib.Critical.cfT G 1 ![ℓ] * u ℓ) := by
  have h := (Equiv.prodComm (FLab N) (FLab N)).hasSum_iff.2 (hF.cross hG)
  refine h.congr_fun fun p => ?_
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  ring

theorem SJ.mul_two (hF : SJ F u) (hG : SJ G u) :
    HasSum (fun p : FLab N × FLab N => YMFlow.Lib.Critical.cfT (fun B => F B * G B) 2 ![p.1, p.2] * (u p.1 * u p.2))
      ((∑' p : FLab N × FLab N, YMFlow.Lib.Critical.cfT F 2 ![p.1, p.2] * (u p.1 * u p.2)) * YMFlow.Lib.Critical.cfT G 0 ![] +
        (∑' ℓ, YMFlow.Lib.Critical.cfT F 1 ![ℓ] * u ℓ) * (∑' ℓ, YMFlow.Lib.Critical.cfT G 1 ![ℓ] * u ℓ) +
        (∑' ℓ, YMFlow.Lib.Critical.cfT F 1 ![ℓ] * u ℓ) * (∑' ℓ, YMFlow.Lib.Critical.cfT G 1 ![ℓ] * u ℓ) +
        YMFlow.Lib.Critical.cfT F 0 ![] * ∑' p : FLab N × FLab N, YMFlow.Lib.Critical.cfT G 2 ![p.1, p.2] * (u p.1 * u p.2)) := by
  refine ((((hF.s2.hasSum.mul_right _).add (hF.cross hG)).add (hF.cross' hG)).add
    (hG.s2.hasSum.mul_left _)).congr_fun fun p => ?_
  rw [cfT_mul2 hF.sm hG.sm]
  ring

theorem SJ.mul_one (hF : SJ F u) (hG : SJ G u) :
    HasSum (fun ℓ => YMFlow.Lib.Critical.cfT (fun B => F B * G B) 1 ![ℓ] * u ℓ)
      ((∑' ℓ, YMFlow.Lib.Critical.cfT F 1 ![ℓ] * u ℓ) * YMFlow.Lib.Critical.cfT G 0 ![] + YMFlow.Lib.Critical.cfT F 0 ![] * ∑' ℓ, YMFlow.Lib.Critical.cfT G 1 ![ℓ] * u ℓ) := by
  refine ((hF.s1.hasSum.mul_right _).add (hG.s1.hasSum.mul_left _)).congr_fun fun p => ?_
  rw [cfT_mul1 hF.sm hG.sm]
  ring

theorem SJ.mul (hF : SJ F u) (hG : SJ G u) : SJ (fun B => F B * G B) u :=
  ⟨fun k es Ys => (hF.sm k es Ys).mul (hG.sm k es Ys), (hF.mul_one hG).summable, (hF.mul_two hG).summable⟩

/-- **The product rule.** -/
theorem jZ_mul (hF : SJ F u) (hG : SJ G u) {n : ℕ} (hn : n ≤ 2) :
    YMFlow.Lib.Critical.jZ (fun B => F B * G B) u n = ∑ q ∈ Finset.antidiagonal n, YMFlow.Lib.Critical.jZ F u q.1 * YMFlow.Lib.Critical.jZ G u q.2 := by
  interval_cases n
  · simpa [YMFlow.Lib.Critical.jZ_zero] using cfT_mul0 hF.sm hG.sm
  · rw [YMFlow.Lib.Critical.jZ_one, (hF.mul_one hG).tsum_eq]
    simp [Finset.Nat.antidiagonal_succ, YMFlow.Lib.Critical.jZ_zero, YMFlow.Lib.Critical.jZ_one]
    ring
  · rw [YMFlow.Lib.Critical.jZ_two, (hF.mul_two hG).tsum_eq]
    simp [Finset.Nat.antidiagonal_succ, YMFlow.Lib.Critical.jZ_zero, YMFlow.Lib.Critical.jZ_one, YMFlow.Lib.Critical.jZ_two]
    ring

/-! ## Sums -/

theorem cfT_fsum {ι : Type} (S : Finset ι) {F : ι → Field ℤ (Lie N) → ℝ} (h : ∀ s ∈ S, SmoothSlicesAt 2 (F s) 0)
    {n : ℕ} (hn : n ≤ 2) (ℓ : Fin n → FLab N) : YMFlow.Lib.Critical.cfT (fun B => ∑ s ∈ S, F s B) n ℓ = ∑ s ∈ S, YMFlow.Lib.Critical.cfT (F s) n ℓ :=
  YMFlow.Lib.Critical.dirDeriv_finset_sum S 0 _ _ fun s hs => (h s hs _ _ _).of_le (by exact_mod_cast hn)

theorem SJ.sum {ι : Type} (S : Finset ι) {F : ι → Field ℤ (Lie N) → ℝ} (h : ∀ s ∈ S, SJ (F s) u) :
    SJ (fun B => ∑ s ∈ S, F s B) u := by
  refine ⟨fun k es Ys => ContDiffAt.sum fun s hs => (h s hs).sm k es Ys, ?_, ?_⟩
  · refine (summable_sum fun s hs => (h s hs).s1).congr fun ℓ => ?_
    rw [cfT_fsum S (fun s hs => (h s hs).sm) (by norm_num), Finset.sum_mul]
  · refine (summable_sum fun s hs => (h s hs).s2).congr fun ℓ => ?_
    rw [cfT_fsum S (fun s hs => (h s hs).sm) le_rfl, Finset.sum_mul]

theorem jZ_sum {ι : Type} (S : Finset ι) {F : ι → Field ℤ (Lie N) → ℝ} (h : ∀ s ∈ S, SJ (F s) u) {n : ℕ} (hn : n ≤ 2) :
    YMFlow.Lib.Critical.jZ (fun B => ∑ s ∈ S, F s B) u n = ∑ s ∈ S, YMFlow.Lib.Critical.jZ (F s) u n := by
  interval_cases n
  · simp only [YMFlow.Lib.Critical.jZ_zero]; exact cfT_fsum S (fun s hs => (h s hs).sm) (by norm_num) _
  · simp only [YMFlow.Lib.Critical.jZ_one]
    rw [← Summable.tsum_finsetSum fun s hs => (h s hs).s1]
    refine tsum_congr fun ℓ => ?_
    rw [cfT_fsum S (fun s hs => (h s hs).sm) (by norm_num), Finset.sum_mul]
  · simp only [YMFlow.Lib.Critical.jZ_two]
    rw [← Finset.sum_div, ← Summable.tsum_finsetSum fun s hs => (h s hs).s2]
    refine congrArg (· / 2) (tsum_congr fun ℓ => ?_)
    rw [cfT_fsum S (fun s hs => (h s hs).sm) le_rfl, Finset.sum_mul]

theorem cfT_const (c : ℝ) {n : ℕ} (ℓ : Fin n → FLab N) : YMFlow.Lib.Critical.cfT (fun _ => c) n ℓ = if n = 0 then c else 0 := by
  unfold YMFlow.Lib.Critical.cfT dirDeriv
  rcases n with _ | n
  · simp
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]; simp

theorem SJ.const (c : ℝ) : SJ (N := N) (fun _ => c) u :=
  ⟨fun _ _ _ => contDiffAt_const, by simp [cfT_const], by simp [cfT_const]⟩

theorem jZ_const (c : ℝ) {n : ℕ} (hn : n ≤ 2) : YMFlow.Lib.Critical.jZ (N := N) (fun _ => c) u n = if n = 0 then c else 0 := by
  interval_cases n
  · simp [YMFlow.Lib.Critical.jZ_zero, cfT_const]
  · simp [YMFlow.Lib.Critical.jZ_one, cfT_const]
  · simp [YMFlow.Lib.Critical.jZ_two, cfT_const]

/-- **Infinite sums**, when the derivatives are the sums of the derivatives and the double sums converge. -/
theorem jZ_tsum {ι : Type} {F : ι → Field ℤ (Lie N) → ℝ} {F0 : Field ℤ (Lie N) → ℝ}
    (h0 : ∀ n ≤ 2, ∀ ℓ : Fin n → FLab N, YMFlow.Lib.Critical.cfT F0 n ℓ = ∑' i, YMFlow.Lib.Critical.cfT (F i) n ℓ)
    (h1 : Summable fun p : ι × FLab N => YMFlow.Lib.Critical.cfT (F p.1) 1 ![p.2] * u p.2)
    (h2 : Summable fun p : ι × (FLab N × FLab N) => YMFlow.Lib.Critical.cfT (F p.1) 2 ![p.2.1, p.2.2] * (u p.2.1 * u p.2.2))
    {n : ℕ} (hn : n ≤ 2) : YMFlow.Lib.Critical.jZ F0 u n = ∑' i, YMFlow.Lib.Critical.jZ (F i) u n := by
  interval_cases n
  · exact h0 0 (by norm_num) _
  · simp only [YMFlow.Lib.Critical.jZ_one]
    rw [← Summable.tsum_comm (f := fun i ℓ => YMFlow.Lib.Critical.cfT (F i) 1 ![ℓ] * u ℓ) h1]
    exact tsum_congr fun ℓ => by rw [h0 1 (by norm_num), tsum_mul_right]
  · simp only [YMFlow.Lib.Critical.jZ_two]
    rw [tsum_div_const, ← Summable.tsum_comm (f := fun i (p : FLab N × FLab N) => YMFlow.Lib.Critical.cfT (F i) 2 ![p.1, p.2] * (u p.1 * u p.2)) h2]
    exact congrArg (· / 2) (tsum_congr fun ℓ => by rw [h0 2 le_rfl, tsum_mul_right])

/-! ## Localised derivatives -/

theorem LocB.jb {y : Pt ℤ} (h : YMFlow.Lib.Critical.LocB F y 2) : YMFlow.Lib.Critical.JB F y := by
  obtain ⟨hs, K, a, hK, ha, hb⟩ := h
  refine ⟨hs, K, a, hK, ha, fun n hn ℓ => ?_⟩
  rw [cfT_dD]
  refine (hb _ (by simpa using hn)).trans (le_of_eq ?_)
  rw [List.map_ofFn, List.prod_ofFn]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  have h1 : ‖lieBasis N (ℓ r).2‖ = 1 := (lieBasis N).orthonormal.1 _
  simp [YMFlow.Lib.Critical.wt, Lib.Taylor.dirOf, h1]

theorem JB.sj {y : Pt ℤ} (h : YMFlow.Lib.Critical.JB F y) (hu : YMFlow.Lib.Critical.LG u) : SJ F u := by
  refine ⟨h.1, ?_, ?_⟩
  · have h1 := (Equiv.funUnique (Fin 1) (FLab N)).symm.summable_iff.2 (h.summable hu (n := 1) (by norm_num))
    refine h1.congr fun ℓ => ?_
    simp only [Function.comp_apply, Finset.univ_unique, Finset.prod_singleton]
    congr 2; funext r; fin_cases r; rfl
  · have h1 := (finTwoArrowEquiv (FLab N)).symm.summable_iff.2 (h.summable hu (n := 2) le_rfl)
    refine h1.congr fun p => ?_
    simp [Fin.prod_univ_two, finTwoArrowEquiv]

theorem insertCoef_eq {f : Field ℤ (SU N) → ℝ} {y : Pt ℤ} (h : YMFlow.Lib.Critical.JB (fun B => f (expField B)) y) (A : Field ℤ (Lie N))
    (hu : YMFlow.Lib.Critical.LG fun ℓ => YMFlow.Lib.Critical.crd A ℓ) {n : ℕ} (hn : n ≤ 2) :
    insertCoef f n A = YMFlow.Lib.Critical.jZ (fun B => f (expField B)) (fun ℓ => YMFlow.Lib.Critical.crd A ℓ) n := YMFlow.Lib.Critical.tIns_eq h A hu hn

end YMFlow.M3.Proofs.FieldEnergyS
