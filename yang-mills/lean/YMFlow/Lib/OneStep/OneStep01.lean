module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Step
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc09

/-!
# YMFlow.Lib.OneStep.OneStep01

Library subject `OneStep`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Data.Poly`
- `YMFlow.M1.Proofs.Fluctuation.Tb`
- `YMFlow.M1.Proofs.KForm.Shift`
- `YMFlow.M1.Proofs.PerRule.Local`
- `YMFlow.M2.Proofs.TreePolyN.Loop`
- `YMFlow.M1.Proofs.Backstep.Norms`
- `YMFlow.M1.Proofs.Data.Absorb`
- `YMFlow.M1.Proofs.KForm.Cover`
- `YMFlow.M1.Proofs.Km.Class`
- `YMFlow.M1.Proofs.Normal.Chart`
- `YMFlow.M1.Proofs.Normal.WLim2`
- `YMFlow.M1.Proofs.Stability.ClassBasic`
- `YMFlow.M1.Proofs.Symbols.Wave`
- `YMFlow.M2.Proofs.FlowSeries.Cover`
- `YMFlow.M1.Proofs.Normal.Center`
- `YMFlow.M1.Proofs.Byparts.Weight`
- `YMFlow.M1.Proofs.Normal.Conv`
- `YMFlow.M1.Proofs.Normal.Family`
- `YMFlow.M1.Proofs.Normal.WFam`
- `YMFlow.M1.Proofs.Data.Terms`
- `YMFlow.M2.Proofs.LaplaceRadius.WPart`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.OneStep

theorem rpow_le_exp_mul {p b x : ℝ} (hp : 0 ≤ p) (hb : 0 < b) (hx : 0 ≤ x) :
    x ^ p ≤ (p / b) ^ p * Real.exp (b * x - p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [Real.rpow_zero, one_mul]
    exact Real.one_le_exp_iff.2 (by nlinarith [mul_nonneg hb.le hx])
  · have hz : 0 ≤ b * x / p := by positivity
    have h1 : b * x / p ≤ Real.exp (b * x / p - 1) := by
      have := Real.add_one_le_exp (b * x / p - 1)
      linarith
    have h2 : (b * x / p) ^ p ≤ Real.exp (b * x / p - 1) ^ p := Real.rpow_le_rpow hz h1 hp.le
    have h3 : Real.exp (b * x / p - 1) ^ p = Real.exp (b * x - p) := by
      rw [← Real.exp_mul]
      congr 1
      field_simp
    have h4 : x = (p / b) * (b * x / p) := by field_simp
    calc x ^ p = ((p / b) * (b * x / p)) ^ p := by rw [← h4]
      _ = (p / b) ^ p * (b * x / p) ^ p := Real.mul_rpow (by positivity) hz
      _ ≤ (p / b) ^ p * Real.exp (b * x - p) := by rw [← h3]; gcongr

theorem poly_le {p c ℓ R' u : ℝ} (hp : 0 ≤ p) (hc : 0 < c) (hℓ : 1 ≤ ℓ) (hR : 0 ≤ R')
    (hRu : R' ≤ u) :
    (1 + u) ^ p ≤ (2 * p / c) ^ p * Real.exp (c / 2) * ℓ ^ (2 * p) *
      (Real.exp (-(c * R') / (2 * ℓ ^ 2)) * Real.exp (c * u / ℓ ^ 2)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ
  have hb : 0 < c / (2 * ℓ ^ 2) := by positivity
  have hu : 0 ≤ u := hR.trans hRu
  have h1 := rpow_le_exp_mul (p := p) (x := 1 + u) hp hb (by linarith)
  have h2 : p / (c / (2 * ℓ ^ 2)) = (2 * p / c) * ℓ ^ 2 := by field_simp
  have h3 : ((2 * p / c) * ℓ ^ 2) ^ p = (2 * p / c) ^ p * ℓ ^ (2 * p) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hℓ0.le, Real.rpow_two]
  have h4 : Real.exp (c / (2 * ℓ ^ 2) * (1 + u) - p) ≤
      Real.exp (c / 2) * (Real.exp (-(c * R') / (2 * ℓ ^ 2)) * Real.exp (c * u / ℓ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have e1 : c / (2 * ℓ ^ 2) ≤ c / 2 := by
      apply div_le_div_of_nonneg_left hc.le (by norm_num); nlinarith
    have e2 : c / (2 * ℓ ^ 2) * u + (c * R') / (2 * ℓ ^ 2) ≤ c * u / ℓ ^ 2 := by
      have : c / (2 * ℓ ^ 2) * u + (c * R') / (2 * ℓ ^ 2) ≤ c / (2 * ℓ ^ 2) * u + (c * u) / (2 * ℓ ^ 2) := by
        gcongr
      refine this.trans (le_of_eq ?_)
      field_simp
      ring
    have e3 : -(c * R') / (2 * ℓ ^ 2) = -((c * R') / (2 * ℓ ^ 2)) := by ring
    rw [e3]
    nlinarith
  calc (1 + u) ^ p ≤ (p / (c / (2 * ℓ ^ 2))) ^ p * Real.exp (c / (2 * ℓ ^ 2) * (1 + u) - p) := h1
    _ ≤ ((2 * p / c) * ℓ ^ 2) ^ p * (Real.exp (c / 2) *
        (Real.exp (-(c * R') / (2 * ℓ ^ 2)) * Real.exp (c * u / ℓ ^ 2))) := by
        rw [h2]; gcongr
    _ = _ := by rw [h3]; ring

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow

theorem abs_sum_centred_le (p : BlockParams) (c : Fin p.r → Pt ℤ)
    (hc : c ∈ Fintype.piFinset fun _ : Fin p.r => centredCube p.b) (i : Dir) :
    |∑ k, c k i| ≤ (p.r * p.b : ℕ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hk : ∀ k, |c k i| ≤ (p.b : ℤ) := by
    intro k
    have h1 := Fintype.mem_piFinset.1 hc k
    have h2 := Fintype.mem_piFinset.1 h1 i
    rw [Finset.mem_Icc] at h2
    rw [abs_le]
    constructor <;> omega
  calc ∑ k, |c k i| ≤ ∑ _k : Fin p.r, (p.b : ℤ) := Finset.sum_le_sum fun k _ => hk k
    _ = (p.r * p.b : ℕ) := by simp

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ}

theorem gaugeInv_shift {f : Field ℤ (SU N) → ℝ} (hf : GaugeInv f) (x : Pt ℤ) :
    GaugeInv (fun V => f (translate x V)) := by
  intro g U
  have : translate x (gaugeAct g U) = gaugeAct (fun p => g (p + x)) (translate x U) := by
    funext e
    simp only [translate, gaugeAct, Link.tgt, add_right_comm]
  show f (translate x (gaugeAct g U)) = f (translate x U)
  rw [this]
  exact hf _ _

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {R : Type} [CommRing R] [DecidableEq R]

theorem summable_cNorm_weight (W : LocalTerms N c Cj) (n : ℕ) :
    Summable fun X : Finset (Link ℤ) => Real.exp (c * dOrigin X) * (cNorm (W.a X) X n).toReal := by
  have hne : ∑' X : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * dOrigin X)) *
      cNorm (W.a X) X n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (W.summable n)
  have := ENNReal.summable_toReal hne
  refine this.congr fun X => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem summable_cNorm (W : LocalTerms N c Cj) (n : ℕ) :
    Summable fun X : Finset (Link ℤ) => (cNorm (W.a X) X n).toReal := by
  refine Summable.of_nonneg_of_le (fun X => ENNReal.toReal_nonneg) (fun X => ?_)
    (summable_cNorm_weight W n)
  have h1 : 1 ≤ Real.exp (c * dOrigin X) := by
    apply Real.one_le_exp
    exact mul_nonneg W.c_pos.le (Nat.cast_nonneg _)
  exact le_mul_of_one_le_left ENNReal.toReal_nonneg h1

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow

/-- The `|t|` signed links of the straight path from `w0` in the direction `k` by `t` steps. -/
def segL (w0 : Pt ℤ) (k : Dir) (t : ℤ) : List (Link ℤ × Bool) :=
  if 0 ≤ t then (List.range t.toNat).map (fun j : ℕ => ((w0 + (j : ℤ) • unit k, k), true))
  else (List.range (-t).toNat).map (fun j : ℕ => ((w0 + (-((j : ℤ) + 1)) • unit k, k), false))

/-- The signed links of the path from `0` to `z`. -/
def pathL (z : Pt ℤ) : List (Link ℤ × Bool) :=
  segL (YMFlow.Lib.Graphs.offPt z 0) 0 (z 0) ++ segL (YMFlow.Lib.Graphs.offPt z 1) 1 (z 1) ++ segL (YMFlow.Lib.Graphs.offPt z 2) 2 (z 2) ++
    segL (YMFlow.Lib.Graphs.offPt z 3) 3 (z 3)

/-- The inverse path. -/
def invL (L : List (Link ℤ × Bool)) : List (Link ℤ × Bool) := L.reverse.map fun a => (a.1, !a.2)

/-- The signed links of the loop of the link `(z, i)`. -/
def loopL (z : Pt ℤ) (i : Dir) : List (Link ℤ × Bool) :=
  pathL z ++ [((z, i), true)] ++ invL (pathL (z + unit i))

/-- The ordered product of `U f` or `(U f)⁻¹` along a list of signed links. -/
def lval {G : Type} [Group G] (U : Link ℤ → G) (l : List (Link ℤ × Bool)) : G :=
  (l.map fun f => if f.2 then U f.1 else (U f.1)⁻¹).prod

theorem lval_append {G : Type} [Group G] (U : Link ℤ → G) (l l' : List (Link ℤ × Bool)) :
    lval U (l ++ l') = lval U l * lval U l' := by
  simp [lval]

theorem pathPt_eq (z : Pt ℤ) (k : ℕ) : pathPt (0 : Pt ℤ) z k = YMFlow.Lib.Graphs.offPt z k := by
  funext a
  simp only [pathPt, zero_add, Finset.sum_apply]
  rw [Finset.sum_eq_single a]
  · by_cases h : (a : ℕ) < k <;> simp [h, YMFlow.Lib.Graphs.offPt, unit]
  · intro b _ hb
    split_ifs
    · simp [unit, Ne.symm hb]
    · rfl
  · simp

theorem segPos_eq {G : Type} [Group G] (U : Link ℤ → G) (w0 : Pt ℤ) (k : Dir) (n : ℕ) :
    segPos U w0 k n =
      lval U ((List.range n).map fun j : ℕ => ((w0 + (j : ℤ) • unit k, k), true)) := by
  induction n with
  | zero => simp [segPos, lval]
  | succ n ih =>
    rw [segPos, ih, List.range_succ, List.map_append, lval_append]
    simp [lval]

theorem segNeg_eq {G : Type} [Group G] (U : Link ℤ → G) (w0 : Pt ℤ) (k : Dir) (n : ℕ) :
    segNeg U w0 k n =
      lval U ((List.range n).map fun j : ℕ => ((w0 + (-((j : ℤ) + 1)) • unit k, k), false)) := by
  induction n with
  | zero => simp [segNeg, lval]
  | succ n ih =>
    have h2 : w0 - ((n + 1 : ℕ) : ℤ) • (unit k : Pt ℤ) = w0 + (-((n : ℤ) + 1)) • unit k := by
      push_cast
      rw [neg_smul, sub_eq_add_neg]
    rw [segNeg, ih, List.range_succ, List.map_append, lval_append, h2]
    simp [lval]

theorem segProd_eq {G : Type} [Group G] (U : Link ℤ → G) (w0 : Pt ℤ) (k : Dir) (t : ℤ) :
    segProd U w0 k t = lval U (segL w0 k t) := by
  unfold segProd segL
  split_ifs
  · exact segPos_eq U w0 k _
  · exact segNeg_eq U w0 k _

theorem pathProd_eq {G : Type} [Group G] (U : Link ℤ → G) (z : Pt ℤ) :
    pathProd U 0 z = lval U (pathL z) := by
  unfold pathProd pathL
  simp only [pathPt_eq, segProd_eq, lval_append]

theorem lval_invL {G : Type} [Group G] (U : Link ℤ → G) (L : List (Link ℤ × Bool)) :
    lval U (invL L) = (lval U L)⁻¹ := by
  induction L with
  | nil => simp [invL, lval]
  | cons a L ih =>
    have : invL (a :: L) = invL L ++ [(a.1, !a.2)] := by simp [invL]
    rw [this, lval_append, ih]
    have h2 : (a :: L) = [a] ++ L := rfl
    rw [h2, lval_append, mul_inv_rev]
    obtain ⟨w, s⟩ := a
    cases s <;> simp [lval]

theorem loopHol_eq_lval {G : Type} [Group G] (U : Link ℤ → G) (z : Pt ℤ) (i : Dir) :
    loopHol U 0 z i = lval U (loopL z i) := by
  unfold loopHol loopL
  rw [lval_append, lval_append, lval_invL, pathProd_eq, pathProd_eq]
  have hz : ((0 : Pt ℤ) + fun k => (Int.cast (z k) : ℤ)) = z := by funext k; simp
  rw [hz]
  simp [lval]

theorem segL_fst_nodup (w0 : Pt ℤ) (k : Dir) (t : ℤ) : ((segL w0 k t).map Prod.fst).Nodup := by
  unfold segL
  split_ifs
  · rw [List.map_map]
    refine List.Nodup.map (fun j j' h => ?_) List.nodup_range
    have := congrFun (congrArg Prod.fst h) k
    simp [YMFlow.Lib.Misc.unit_apply] at this
    exact_mod_cast this
  · rw [List.map_map]
    refine List.Nodup.map (fun j j' h => ?_) List.nodup_range
    have := congrFun (congrArg Prod.fst h) k
    simp [YMFlow.Lib.Misc.unit_apply] at this
    exact_mod_cast this

theorem segL_dir (w0 : Pt ℤ) (k : Dir) (t : ℤ) : ∀ e ∈ segL w0 k t, e.1.2 = k := by
  unfold segL
  split_ifs <;> simp

theorem pathL_fst_nodup (z : Pt ℤ) : ((pathL z).map Prod.fst).Nodup := by
  have hd : ∀ m m' : Dir, m ≠ m' → ∀ a ∈ (segL (YMFlow.Lib.Graphs.offPt z m) m (z m)).map Prod.fst,
      ∀ b ∈ (segL (YMFlow.Lib.Graphs.offPt z m') m' (z m')).map Prod.fst, a ≠ b := by
    intro m m' hmm a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    have h1 := segL_dir _ _ _ a' ha'
    have h2 := segL_dir _ _ _ b' hb'
    exact hmm (h1.symm.trans ((congrArg Prod.snd hab).trans h2))
  simp only [pathL, List.map_append]
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2 ⟨segL_fst_nodup _ _ _,
    segL_fst_nodup _ _ _, fun a ha b hb => hd 0 1 (by decide) a ha b hb⟩, segL_fst_nodup _ _ _,
    fun a ha b hb => ?_⟩, segL_fst_nodup _ _ _, fun a ha b hb => ?_⟩
  · rcases List.mem_append.1 ha with ha | ha
    · exact hd 0 2 (by decide) a ha b hb
    · exact hd 1 2 (by decide) a ha b hb
  · rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · exact hd 0 3 (by decide) a ha b hb
      · exact hd 1 3 (by decide) a ha b hb
    · exact hd 2 3 (by decide) a ha b hb

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N d : ℕ}

theorem exp_weight_le {ν : ℝ} (hν : 0 ≤ ν) {l : ℕ} (es : Fin l → Link ℤ) :
    ENNReal.ofReal (Real.exp (0 * tupleRadius es)) ≤ ENNReal.ofReal (Real.exp (ν * tupleRadius es)) :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by rw [zero_mul]; positivity))

theorem wnorm_mono_Backstep (P : Poly N d) {ν : ℝ} (hν : 0 ≤ ν) : P.wnorm 0 ≤ P.wnorm ν := by
  unfold Poly.wnorm
  exact Finset.sum_le_sum fun l _ => ENNReal.tsum_le_tsum fun es => by
    gcongr ?_ * _
    exact exp_weight_le hν es

theorem wnormNC_mono (P : Poly N d) {ν : ℝ} (hν : 0 ≤ ν) : P.wnormNC 0 ≤ P.wnormNC ν := by
  unfold Poly.wnormNC
  exact Finset.sum_le_sum fun l _ => ENNReal.tsum_le_tsum fun es => by
    gcongr ?_ * _
    exact exp_weight_le hν es

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

theorem absorb {M p c ℓ ℓ' q τ s u R' : ℝ} {j l : ℕ} (hM : 0 ≤ M) (hp : 0 ≤ p) (hc : 0 < c)
    (hℓ : 1 ≤ ℓ) (hℓ' : 0 < ℓ') (hℓℓ : ℓ' ≤ ℓ) (hR : 0 ≤ R') (hRu : R' ≤ u) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hq : 1 ≤ q) (hsτ : s ≤ q * τ) (hl : l ≤ j + 1) (hj : j + 1 ≤ 6) :
    M * (1 + u) ^ p * s ^ (j + 1) ≤
      (M * ((2 * p / c) ^ p * Real.exp (c / 2)) * ℓ ^ (2 * p) *
        Real.exp (-(c * R') / (2 * ℓ ^ 2)) * q ^ 6) * (Real.exp (c * u / ℓ' ^ 2) * τ ^ l) := by
  have hu : 0 ≤ u := hR.trans hRu
  have hτ : 0 ≤ τ := by
    by_contra h
    push Not at h
    nlinarith
  have h1 := poly_le hp hc hℓ hR hRu
  have h2 : s ^ (j + 1) ≤ q ^ 6 * τ ^ l := by
    calc s ^ (j + 1) ≤ s ^ l := pow_le_pow_of_le_one hs0 hs1 hl
      _ ≤ (q * τ) ^ l := pow_le_pow_left₀ hs0 hsτ l
      _ = q ^ l * τ ^ l := mul_pow _ _ _
      _ ≤ q ^ 6 * τ ^ l := by
        gcongr
        omega
  have h3 : Real.exp (c * u / ℓ ^ 2) ≤ Real.exp (c * u / ℓ' ^ 2) := by
    apply Real.exp_le_exp.2
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ hℓ'.le hℓℓ 2
  have h4 : (1 + u) ^ p ≤ (2 * p / c) ^ p * Real.exp (c / 2) * ℓ ^ (2 * p) *
      (Real.exp (-(c * R') / (2 * ℓ ^ 2)) * Real.exp (c * u / ℓ' ^ 2)) :=
    h1.trans (by gcongr)
  have hq6 : 0 ≤ q ^ 6 := by positivity
  calc M * (1 + u) ^ p * s ^ (j + 1) ≤ M * ((2 * p / c) ^ p * Real.exp (c / 2) * ℓ ^ (2 * p) *
      (Real.exp (-(c * R') / (2 * ℓ ^ 2)) * Real.exp (c * u / ℓ' ^ 2))) * (q ^ 6 * τ ^ l) := by
        gcongr
    _ = _ := by ring

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ} {a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ}

theorem coverForm_apply {l : ℕ} (hl : 1 ≤ l) {es : Fin l → Link ℤ} (hs : CoverFormSummable a l es)
    (x : Fin l → Lie N) :
    coverForm a l hl es x = ∑' t : Pt ℤ × Finset (Link ℤ),
      derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es x := by
  have hsm := Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (f := fun t : Pt ℤ × Finset (Link ℤ) =>
      derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es) hs
  have h := ContinuousMultilinearMap.tsum_eval hsm x
  exact h

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal

theorem wnorm_mono {K : Kern} {ν ν' : ℝ} (h : ν ≤ ν') : K.wnorm ν ≤ K.wnorm ν' := by
  unfold Kern.wnorm
  refine iSup_mono fun e => max_le_max ?_ ?_ <;>
  · refine ENNReal.tsum_le_tsum fun e' => ?_
    gcongr

theorem wnorm0_ne_top {η ν : ℝ} {K : Kern} (hν : 0 ≤ ν) (h : InClass η ν K) : K.wnorm 0 ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((wnorm_mono hν).trans h.2.2.1)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

/-- `e ↦ σ e` is a bijection from `X` onto `σ·X`. -/
def imgEquiv (σ : PointSym) (X : Finset (Link ℤ)) : X ≃ σ.imageSet X :=
  Equiv.ofBijective (fun e => ⟨YMFlow.Lib.LatticeSym.linkMap σ e.1, Finset.mem_image_of_mem _ e.2⟩)
    ⟨fun a b h => Subtype.ext (YMFlow.Lib.LatticeSym.lk_injective σ (congrArg Subtype.val h)), fun f => by
      obtain ⟨f, hf⟩ := f
      rw [YMFlow.Lib.LatticeSym.imageSet_eq, Finset.mem_image] at hf
      obtain ⟨e, he, rfl⟩ := hf
      exact ⟨⟨e, he⟩, rfl⟩⟩

theorem dependsOn_pull (σ : PointSym) {f : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hf : DependsOn f (X : Set (Link ℤ))) :
    DependsOn (fun V => f ((σ.toSym : Sym ℤ).pull V)) (σ.imageSet X : Set (Link ℤ)) :=
  PointSym.pull_dependsOn σ hf

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open Filter Topology
open YMFlow

theorem kdot_sub (k : Dir → ℝ) (x y : Pt ℤ) : kdot k (x - y) = kdot k x - kdot k y := by
  unfold kdot
  simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow Matrix
open scoped ENNReal

theorem wnorm_mono_Stability {ν ν' : ℝ} (h : ν' ≤ ν) (K : Kern) : K.wnorm ν' ≤ K.wnorm ν := by
  unfold Kern.wnorm
  refine iSup_mono fun e => max_le_max ?_ ?_
  · refine ENNReal.tsum_le_tsum fun e' => ?_
    refine mul_le_mul_left ?_ _
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
      have : (0 : ℝ) ≤ ldist e e' := Nat.cast_nonneg _
      nlinarith))
  · refine ENNReal.tsum_le_tsum fun e' => ?_
    refine mul_le_mul_left ?_ _
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
      have : (0 : ℝ) ≤ ldist e' e := Nat.cast_nonneg _
      nlinarith))

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow Matrix

theorem ewave_zero (k : Dir → ℝ) : ewave k 0 = 1 := by
  simp [ewave, kdot]

theorem card_centredCube {b : ℕ} (hb : Odd b) : (centredCube b).card = b ^ 4 := by
  obtain ⟨m, rfl⟩ := hb
  unfold centredCube
  rw [Fintype.card_piFinset]
  have : (Finset.Icc (-((((2 * m + 1 : ℕ) : ℤ) - 1) / 2)) ((((2 * m + 1 : ℕ) : ℤ) - 1) / 2)).card
      = 2 * m + 1 := by
    rw [Int.card_Icc]; push_cast; omega
  rw [Finset.prod_const, Finset.card_univ, this]
  simp

/-- The fine link of the row of `T` at `f`, for the choice `c` of the cube points and the step `n`. -/
noncomputable def tpt (b r : ℕ) (f : Link ℤ) (c : Fin r → Pt ℤ) (n : ℕ) : Link ℤ :=
  (coarseZ b f.1 + ∑ l, c l + (n : ℤ) • unit f.2, f.2)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem isCk_of_smooth (W : LocalTerms N c Cj) (l : ℕ) (X : Finset (Link ℤ)) :
    IsCk (l : WithTop ℕ∞) (W.a X) X := fun U =>
  (W.smooth X U).of_le (by exact_mod_cast le_top)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

theorem le_supDeriv (f : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (U : Field ℤ (SU N)) (i : ℕ) :
    (‖derivX f X U i‖₊ : ℝ≥0∞) ≤ supDeriv f X i :=
  le_iSup (fun U => (‖derivX f X U i‖₊ : ℝ≥0∞)) U

theorem le_cNorm (f : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (U : Field ℤ (SU N)) {i j : ℕ}
    (hij : i ≤ j) : (‖derivX f X U i‖₊ : ℝ≥0∞) ≤ cNorm f X j :=
  (le_supDeriv f X U i).trans
    (le_iSup₂ (f := fun i (_ : i ∈ Finset.range (j + 1)) => supDeriv f X i) i
      (Finset.mem_range.2 (by omega)))

theorem cNorm_le_of_forall (f : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (j : ℕ) (B : ℝ≥0∞)
    (h : ∀ U, ∀ i ≤ j, (‖derivX f X U i‖₊ : ℝ≥0∞) ≤ B) : cNorm f X j ≤ B := by
  unfold cNorm supDeriv
  refine iSup₂_le fun i hi => iSup_le fun U => h U i (by simpa [Nat.lt_succ_iff] using hi)

theorem contDiffAt_nat_of_isCk {f : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hs : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f X) (U : Field ℤ (SU N)) (i : ℕ) :
    ContDiffAt ℝ i (chart f X U) 0 :=
  (hs U).of_le (by exact_mod_cast le_top)

/-- The derivative of a finite combination `r ∑ g_σ` is the combination of the derivatives. -/
theorem derivX_avg_le {ι : Type} (s : Finset ι) (g : ι → Field ℤ (SU N) → ℝ) (r : ℝ)
    (Y : Finset (Link ℤ)) (U : Field ℤ (SU N)) (i : ℕ)
    (hg : ∀ σ ∈ s, ContDiffAt ℝ i (chart (g σ) Y U) 0) :
    (‖derivX (fun V => r * ∑ σ ∈ s, g σ V) Y U i‖₊ : ℝ≥0∞) ≤
      (‖r‖₊ : ℝ≥0∞) * ∑ σ ∈ s, (‖derivX (g σ) Y U i‖₊ : ℝ≥0∞) := by
  have hc : chart (fun V => r * ∑ σ ∈ s, g σ V) Y U =
      fun a => r • ∑ σ ∈ s, chart (g σ) Y U a := by
    funext a
    simp [chart]
  have hsum : ContDiffAt ℝ i (fun a => ∑ σ ∈ s, chart (g σ) Y U a) 0 := ContDiffAt.sum hg
  have hd : derivX (fun V => r * ∑ σ ∈ s, g σ V) Y U i =
      r • ∑ σ ∈ s, derivX (g σ) Y U i := by
    unfold derivX
    rw [hc, iteratedFDeriv_const_smul_apply' hsum, iteratedFDeriv_fun_sum_apply hg]
  have h1 : ‖derivX (fun V => r * ∑ σ ∈ s, g σ V) Y U i‖₊ ≤
      ‖r‖₊ * ∑ σ ∈ s, ‖derivX (g σ) Y U i‖₊ := by
    rw [hd]
    refine (nnnorm_smul_le r (∑ σ ∈ s, derivX (g σ) Y U i)).trans ?_
    gcongr
    exact nnnorm_sum_le s (fun σ => derivX (g σ) Y U i)
  calc (‖derivX (fun V => r * ∑ σ ∈ s, g σ V) Y U i‖₊ : ℝ≥0∞)
      ≤ ((‖r‖₊ * ∑ σ ∈ s, ‖derivX (g σ) Y U i‖₊ : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h1
    _ = _ := by push_cast; rfl

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem s_inv_sq (S : EventSetting F m hm1 c₁ χ₀ D) : S.s⁻¹ ^ 2 = F.βs m := by
  have hb : 0 < F.βs m := by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev]
  unfold EventSetting.s
  rw [← Real.rpow_neg hb.le, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  norm_num

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow YMFlow.LocalTerms
open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The weighted sum of part (i) is finite. -/
theorem weighted_ne_top (W : LocalTerms N c Cj) (j : ℕ) :
    ∑' X, ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm (W.a X) X j ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (W.summable j)

/-- Every `‖a_X‖_{C^j}` is finite. -/
theorem cNorm_ne_top (W : LocalTerms N c Cj) (X : Finset (Link ℤ)) (j : ℕ) :
    cNorm (W.a X) X j ≠ ⊤ := by
  intro h
  have h1 := ENNReal.ne_top_of_tsum_ne_top (weighted_ne_top W j) X
  rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'] at h1
  exact h1 rfl

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `σ⁻¹·Y`, the support of the term of the average attached to `σ` and `Y`. -/
def Xs (σ : PointSym) (Y : Finset (Link ℤ)) : Finset (Link ℤ) := (inversePointSym σ).imageSet Y

theorem imageSet_Xs (σ : PointSym) (Y : Finset (Link ℤ)) : σ.imageSet (Xs σ Y) = Y :=
  YMFlow.Lib.LatticeSym.imageSet_imageSet_inv σ Y

theorem dOrigin_le_Xs (σ : PointSym) (Y : Finset (Link ℤ)) : dOrigin Y ≤ dOrigin (Xs σ Y) + 1 := by
  have := YMFlow.Lib.LatticeSym.dOrigin_imageSet_le σ (Xs σ Y)
  rwa [imageSet_Xs] at this

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable (W : LocalTerms N c Cj)

theorem pulled_dep (σ : PointSym) (Y : Finset (Link ℤ)) :
    DependsOn (fun V => W.a (Xs σ Y) ((σ.toSym : Sym ℤ).pull V)) (Y : Set (Link ℤ)) := by
  have := dependsOn_pull σ (W.dep (Xs σ Y))
  rwa [imageSet_Xs] at this

theorem normalize_term_eq (σ : PointSym) (Y : Finset (Link ℤ)) :
    (fun V => W.a (Xs σ Y) ((σ.toSym : Sym ℤ).pull V) - W.a (Xs σ Y) 1) =
      fun V => (fun V => W.a (Xs σ Y) ((σ.toSym : Sym ℤ).pull V)) V -
        (fun V => W.a (Xs σ Y) ((σ.toSym : Sym ℤ).pull V)) 1 := by
  funext V
  simp [YMFlow.Lib.LatticeSym.pull_one']

theorem normalize_dep (Y : Finset (Link ℤ)) : DependsOn (normalizeFamily W.a Y) (Y : Set (Link ℤ)) := by
  intro U U' h
  unfold normalizeFamily
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact congrArg (· - _) (pulled_dep W σ Y U U' h)

theorem normalize_gauge (Y : Finset (Link ℤ)) : GaugeInv (normalizeFamily W.a Y) := by
  intro g U
  unfold normalizeFamily
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [YMFlow.Lib.LatticeSym.pull_gaugeAct, W.gauge]

theorem ofReal_card_inv : ((‖((Fintype.card PointSym : ℝ))⁻¹‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (384⁻¹) := by
  rw [card_pointSym]
  rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (by norm_num)]
  congr 1
  rw [← NNReal.coe_inj]
  simp

theorem tsum_sigma_le (σ : PointSym) (j : ℕ) :
    ∑' Y : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * dOrigin Y)) *
        cNorm (W.a (Xs σ Y)) (Xs σ Y) j ≤ ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Cj j) := by
  have hc := W.c_pos.le
  calc ∑' Y : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * dOrigin Y)) *
        cNorm (W.a (Xs σ Y)) (Xs σ Y) j
      ≤ ∑' Y : Finset (Link ℤ), ENNReal.ofReal (Real.exp c) *
          (ENNReal.ofReal (Real.exp (c * dOrigin (Xs σ Y))) * cNorm (W.a (Xs σ Y)) (Xs σ Y) j) := by
        refine ENNReal.tsum_le_tsum fun Y => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        gcongr
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := dOrigin_le_Xs σ Y
        have h2 : (dOrigin Y : ℝ) ≤ dOrigin (Xs σ Y) + 1 := by exact_mod_cast this
        nlinarith
    _ = ENNReal.ofReal (Real.exp c) *
          ∑' Y : Finset (Link ℤ), (fun X : Finset (Link ℤ) => ENNReal.ofReal (Real.exp (c * dOrigin X)) *
            cNorm (W.a X) X j) (YMFlow.Lib.LatticeSym.setEquiv (inversePointSym σ) Y) := by
        rw [ENNReal.tsum_mul_left]
        rfl
    _ = ENNReal.ofReal (Real.exp c) *
          ∑' X : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm (W.a X) X j := by
        rw [(YMFlow.Lib.LatticeSym.setEquiv (inversePointSym σ)).tsum_eq
          (fun X : Finset (Link ℤ) => ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm (W.a X) X j)]
    _ ≤ _ := by gcongr; exact W.summable j

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- Larger constants. -/
def widenLT (W : LocalTerms N c Cj) (Cj' : ℕ → ℝ) (h : ∀ j, Cj j ≤ Cj' j) : LocalTerms N c Cj' where
  c_pos := W.c_pos
  a := W.a
  dep := W.dep
  smooth := W.smooth
  gauge := W.gauge
  summable := fun j => (W.summable j).trans (ENNReal.ofReal_le_ofReal (h j))

theorem widenLT_a (W : LocalTerms N c Cj) (Cj' : ℕ → ℝ) (h : ∀ j, Cj j ≤ Cj' j) :
    (widenLT W Cj' h).a = W.a := rfl

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {ι : Type}

/-- A finite family of local functions `f i` on the link sets `g i`, summed over the indices with
`g i = X`. -/
def fam [Fintype ι] (g : ι → Finset (Link ℤ)) (f : ι → Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (U : Field ℤ (SU N)) : ℝ :=
  ∑ i, if g i = X then f i U else 0

/-- The term of the chart. -/
def tm (g : ι → Finset (Link ℤ)) (f : ι → Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (U : Field ℤ (SU N)) (i : ι) : (X → Lie N) → ℝ :=
  if g i = X then chart (f i) X U else 0

theorem chart_fam [Fintype ι] (g : ι → Finset (Link ℤ)) (f : ι → Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (U : Field ℤ (SU N)) :
    chart (fam g f X) X U = fun a => ∑ i, tm g f X U i a := by
  funext a
  simp only [chart, fam, tm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

theorem contDiff_tm (g : ι → Finset (Link ℤ)) (f : ι → Field ℤ (SU N) → ℝ)
    (X : Finset (Link ℤ)) (U : Field ℤ (SU N)) {n : WithTop ℕ∞}
    (hf : ∀ i, ContDiff ℝ n (chart (f i) (g i) U)) (i : ι) :
    ContDiff ℝ n (tm g f X U i) := by
  unfold tm
  split_ifs with h
  · subst h; exact hf i
  · exact contDiff_const

theorem contDiffAt_fam [Fintype ι] (g : ι → Finset (Link ℤ)) (f : ι → Field ℤ (SU N) → ℝ)
    (X : Finset (Link ℤ)) (U : Field ℤ (SU N))
    (hf : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart (f i) (g i) U)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart (fam g f X) X U) 0 := by
  rw [chart_fam]
  exact (ContDiff.sum fun i _ => contDiff_tm g f X U hf i).contDiffAt

theorem derivX_fam [Fintype ι] (g : ι → Finset (Link ℤ)) (f : ι → Field ℤ (SU N) → ℝ)
    (X : Finset (Link ℤ)) (U : Field ℤ (SU N)) (k : ℕ)
    (hf : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart (f i) (g i) U)) :
    derivX (fam g f X) X U k =
      ∑ i, if g i = X then derivX (f i) X U k else 0 := by
  unfold derivX
  rw [chart_fam, iteratedFDeriv_sum (fun i _ => (contDiff_tm g f X U hf i).of_le
    (by exact_mod_cast le_top))]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold tm
  split_ifs
  · rfl
  · exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := (X → Lie N)) (F := ℝ) (n := k)) 0 |>.trans rfl

theorem enorm_sum_le' {E : Type} [NormedAddCommGroup E] (s : Finset ι) (t : ι → E) :
    (‖∑ i ∈ s, t i‖₊ : ℝ≥0∞) ≤ ∑ i ∈ s, (‖t i‖₊ : ℝ≥0∞) := by
  rw [← ENNReal.ofNNReal_finsetSum]
  exact ENNReal.coe_le_coe.2 (nnnorm_sum_le _ _)

theorem enorm_le_ofReal' {E : Type} [NormedAddCommGroup E] (x : E) (B : ℝ) (h : ‖x‖ ≤ B) :
    (‖x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal B :=
  (le_of_eq (ofReal_norm x).symm).trans (ENNReal.ofReal_le_ofReal h)

theorem cNorm_fam_le [Fintype ι] (g : ι → Finset (Link ℤ)) (f : ι → Field ℤ (SU N) → ℝ)
    (X : Finset (Link ℤ)) (j : ℕ)
    (hf : ∀ i U, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart (f i) (g i) U)) (Bd : ι → ℝ)
    (hB : ∀ i U, ∀ k ≤ j, ‖derivX (f i) (g i) U k‖ ≤ Bd i) :
    cNorm (fam g f X) X j ≤ ∑ i, if g i = X then ENNReal.ofReal (Bd i) else 0 := by
  refine cNorm_le_of_forall _ _ _ _ fun U k hk => ?_
  rw [derivX_fam g f X U k (fun i => hf i U)]
  refine (enorm_sum_le' (E := ContinuousMultilinearMap ℝ (fun _ : Fin k => (X → Lie N)) ℝ)
    Finset.univ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases h : g i = X
  · subst h
    rw [if_pos rfl, if_pos rfl]
    exact enorm_le_ofReal' (E := ContinuousMultilinearMap ℝ (fun _ : Fin k => (g i → Lie N)) ℝ)
      _ _ (hB i U k hk)
  · rw [if_neg h, if_neg h]
    rw [nnnorm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin k => (X → Lie N)) ℝ)]
    simp

theorem tsum_fam_le [Fintype ι] (g : ι → Finset (Link ℤ)) (f : ι → Field ℤ (SU N) → ℝ)
    (c : ℝ) (j : ℕ)
    (hf : ∀ i U, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart (f i) (g i) U)) (Bd : ι → ℝ)
    (hB : ∀ i U, ∀ k ≤ j, ‖derivX (f i) (g i) U k‖ ≤ Bd i) :
    ∑' X : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm (fam g f X) X j ≤
      ∑ i, ENNReal.ofReal (Real.exp (c * dOrigin (g i))) * ENNReal.ofReal (Bd i) := by
  calc _ ≤ ∑' X : Finset (Link ℤ), ∑ i, if g i = X then
        ENNReal.ofReal (Real.exp (c * dOrigin X)) * ENNReal.ofReal (Bd i) else 0 := by
        refine ENNReal.tsum_le_tsum fun X => ?_
        refine (mul_le_mul_right (cNorm_fam_le g f X j hf Bd hB) _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : g i = X
        · subst h; simp
        · simp [h]
    _ = ∑ i, ∑' X : Finset (Link ℤ), if g i = X then
        ENNReal.ofReal (Real.exp (c * dOrigin X)) * ENNReal.ofReal (Bd i) else 0 :=
        Summable.tsum_finsetSum fun i _ => ENNReal.summable
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tsum_eq_single (g i)]
        · simp
        · intro X hX
          simp [Ne.symm hX]

theorem dependsOn_fam [Fintype ι] (g : ι → Finset (Link ℤ)) (f : ι → Field ℤ (SU N) → ℝ)
    (hd : ∀ i, DependsOn (f i) (g i : Set (Link ℤ))) (X : Finset (Link ℤ)) :
    DependsOn (fam g f X) (X : Set (Link ℤ)) := by
  intro U U' h
  unfold fam
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : g i = X
  · subst hi
    rw [if_pos rfl, if_pos rfl]
    exact hd i U U' h
  · rw [if_neg hi, if_neg hi]

theorem gauge_fam [Fintype ι] (g : ι → Finset (Link ℤ)) (f : ι → Field ℤ (SU N) → ℝ)
    (hg : ∀ i, GaugeInv (f i)) (X : Finset (Link ℤ)) : GaugeInv (fam g f X) := by
  intro γ U
  unfold fam
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact hg i γ U
  · rfl

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow
variable {N : ℕ}

/-- The term `A ↦ κ f((exp(sA)) ∘ τ)`. -/
def termFn {R S : Type} [CommRing R] [DecidableEq R] (κ : ℝ) (f : Field S (SU N) → ℝ)
    (τ : Link S → Link R) (s : ℝ) (A : Field R (Lie N)) : ℝ :=
  κ * f (fun y => expField (s • A) (τ y))

/-- The sum `Σ_{1 ≤ l ≤ j} ‖D^l f‖_∞` in `ℝ≥0∞`. -/
def Dsum {S : Type} [CommRing S] [DecidableEq S] (f : Field S (SU N) → ℝ) (Y : Finset (Link S))
    (j : ℕ) : ℝ≥0∞ := ∑ l ∈ Finset.Icc 1 j, supDeriv f Y l

theorem ofReal_norm_eq_coe {E : Type} [SeminormedAddGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = (‖x‖₊ : ℝ≥0∞) := (ofReal_norm x).trans (enorm_eq_nnnorm _)

theorem ofReal_sum_norm_le_Dsum {S : Type} [CommRing S] [DecidableEq S] (f : Field S (SU N) → ℝ)
    (Y : Finset (Link S)) (U : Field S (SU N)) (j : ℕ) :
    ENNReal.ofReal (∑ l ∈ Finset.Icc 1 j, ‖derivX f Y U l‖) ≤ Dsum f Y j := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ContinuousMultilinearMap.opNorm_nonneg _]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [ofReal_norm_eq_coe]
  exact le_iSup (fun U : Field S (SU N) => (‖derivX f Y U l‖₊ : ℝ≥0∞)) U

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ}

/-- The linear map reading a torus field at the links `[f + x]`, `f ∈ X`. -/
def piX {L : ℕ+} (x : Pt (Torus L)) (X : Finset (Link ℤ)) :
    Field (Torus L) (Lie N) →L[ℝ] (X → Lie N) :=
  ContinuousLinearMap.pi fun f => ContinuousLinearMap.proj (projLink L (f.1.1 + liftPt x, f.1.2))

theorem piX_apply {L : ℕ+} (x : Pt (Torus L)) (X : Finset (Link ℤ)) (A : Field (Torus L) (Lie N))
    (f : X) : piX x X A f = A (projLink L (f.1.1 + liftPt x, f.1.2)) := rfl

theorem norm_piX_apply_le {L : ℕ+} (x : Pt (Torus L)) (X : Finset (Link ℤ))
    (A : Field (Torus L) (Lie N)) : ‖piX x X A‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun _ => norm_le_pi_norm A _

theorem norm_piX_le {L : ℕ+} (x : Pt (Torus L)) (X : Finset (Link ℤ)) :
    ‖(piX x X : Field (Torus L) (Lie N) →L[ℝ] (X → Lie N))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
    rw [one_mul]; exact norm_piX_apply_le x X A

theorem norm_piX_sq_le {L : ℕ+} (x : Pt (Torus L)) (X : Finset (Link ℤ))
    (D : Field (Torus L) (Lie N)) :
    ‖piX x X D‖ ^ 2 ≤ ∑ f ∈ X, ‖D (projLink L (f.1 + liftPt x, f.2))‖ ^ 2 := by
  set g : Link ℤ → ℝ := fun f => ‖D (projLink L (f.1 + liftPt x, f.2))‖ with hg
  set S : ℝ := ∑ f ∈ X, g f ^ 2 with hS
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have h1 : ‖piX x X D‖ ≤ Real.sqrt S := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun f => ?_
    have e : ‖piX x X D f‖ = g f.1 := rfl
    rw [e]
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun f => g f ^ 2) (fun _ _ => by positivity) f.2
  have h2 : ‖piX x X D‖ ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [Real.sq_sqrt hs] at h2
  exact h2

/-- `x ↦ [f + x]` is injective, so the sum over `x` of a nonnegative function of `[f + x]` is at
most the sum over all links. -/
theorem sum_shift_le {L : ℕ+} (f : Link ℤ) (g : Link (Torus L) → ℝ) (hg : ∀ e, 0 ≤ g e) :
    ∑ x : Pt (Torus L), g (projLink L (f.1 + liftPt x, f.2)) ≤ ∑ e, g e := by
  have key : ∀ x : Pt (Torus L), proj L (f.1 + liftPt x) = proj L f.1 + x := fun x => by
    funext i; simp [proj, liftPt]
  have hinj : Function.Injective fun x : Pt (Torus L) => projLink L (f.1 + liftPt x, f.2) := by
    intro x x' h
    have h1 : proj L (f.1 + liftPt x) = proj L (f.1 + liftPt x') := congrArg Prod.fst h
    rw [key, key] at h1
    exact add_left_cancel h1
  rw [← Finset.sum_image (g := fun x : Pt (Torus L) => projLink L (f.1 + liftPt x, f.2))
    (fun x _ x' _ h => hinj h)]
  exact Finset.sum_le_univ_sum_of_nonneg hg

/-- The term `(x, X)` of the torus sum in the additive chart. -/
def wterm {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {L : ℕ+}
    (p : Pt (Torus L) × Finset (Link ℤ)) (A : Field (Torus L) (Lie N)) : ℝ :=
  chart (W.a p.2) p.2 1 (piX p.1 p.2 A)

theorem a_translate_eq {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {L : ℕ+} (x : Pt (Torus L))
    (X : Finset (Link ℤ)) (A : Field (Torus L) (Lie N)) :
    W.a X (translate (liftPt x) (periodic L (expField A))) = wterm W (x, X) A := by
  unfold wterm chart
  refine W.dep X _ _ fun e he => ?_
  have he' : e ∈ X := he
  simp [translate, periodic, expField, expMul, extendZero, he', piX_apply]

end YMFlow.Lib.OneStep
