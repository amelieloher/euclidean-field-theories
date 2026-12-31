module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Taylor.PK1
public import YMFlow.Lib.Torus.Torus09

/-!
# YMFlow.Lib.Resolvent.PK2

Library subject `Resolvent`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Compositions.Adjoint`
- `YMFlow.M3.Proofs.Compositions.Assemble`
- `YMFlow.M3.Proofs.Compositions.Class`
- `YMFlow.M3.Proofs.Compositions.Cut`
- `YMFlow.M3.Proofs.Compositions.Extend`
- `YMFlow.M3.Proofs.Compositions.Closure`
- `YMFlow.M3.Proofs.Compositions.Lead0`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow Matrix
variable {N : ℕ} {S S' S₀ : Type}

theorem commute_transpose {M : LieEnd N} {X : Lie N} (h : Commute M (adMat X)) : Commute Mᵀ (adMat X) := by
  have e := congrArg Matrix.transpose h.eq
  rw [Matrix.transpose_mul, Matrix.transpose_mul, YMFlow.Lib.SUChart.adMat_transpose, Matrix.neg_mul, Matrix.mul_neg] at e
  exact (neg_inj.mp e).symm

theorem eval_adj (K : TKer N S S') (t : ℝ) (s : S) (s' : S') : K.adj.eval t s' s = (K.eval t s s')ᵀ := by
  simp only [TKer.eval, TKer.adj, Matrix.transpose_sum, Matrix.transpose_smul]

theorem commColourX_adj {X : Lie N} {K : TKer N S S'} (hC : K.CommColourX X) : K.adj.CommColourX X := by
  intro n s' s
  have e := congrArg Matrix.transpose (hC n s s')
  simp only [Matrix.transpose_mul, YMFlow.Lib.SUChart.adMat_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_inj] at e
  simp only [TKer.adj]
  exact e.symm

theorem norm_iteratedFDeriv_neg (f : (Dir → ℝ) → ℝ) (q : ℕ) (x : Dir → ℝ) :
    ‖iteratedFDeriv ℝ q (fun v => f (-v)) x‖ = ‖iteratedFDeriv ℝ q f (-x)‖ :=
  (LinearIsometryEquiv.neg ℝ (E := Dir → ℝ)).norm_iteratedFDeriv_comp_right f x q

/-- **`FJ* = (JF*)*`.** -/
theorem mul_adj_eq (J : TKer N S S₀) (F : TKer N S' S₀) : F.mul J.adj = (J.mul F.adj).adj := by
  funext n s' s
  simp only [TKer.mul, TKer.adj, Matrix.transpose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : (b : ℕ) + a = n
  · simp only [h, show (a : ℕ) + b = n by omega, if_true, Matrix.transpose_tsum, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · simp only [h, show ¬((a : ℕ) + b = n) by omega, if_false, Matrix.transpose_zero]

theorem mulSummable_adj {J : TKer N S S₀} {F : TKer N S' S₀} (hs : J.MulSummable F.adj) :
    F.MulSummable J.adj := by
  intro a b s' s α β
  refine (hs b a s s' β α).congr fun s₀ => ?_
  simp only [TKer.adj, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun γ _ => mul_comm _ _

/-- The adjoint of a kernel given in transport frames. -/
theorem ofFrame_adj (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (Fr : ℝ → S → S' → LieEnd N)
    (hc : ∀ t s s', Commute (Fr t s s') (adMat X)) :
    (TKer.ofFrame X dS dS' Fr).adj = TKer.ofFrame X dS' dS (fun t s' s => (Fr t s s')ᵀ) := by
  funext n s' s
  funext α β
  simp only [TKer.adj, Matrix.transpose_apply, TKer.ofFrame]
  congr 1
  funext t
  rw [← Matrix.transpose_apply (Upsilon X t (dS.pos s) (dS'.pos s') * Fr t s s'), Matrix.transpose_mul,
    YMFlow.Lib.Misc.Upsilon_transpose, ← (YMFlow.Lib.Torus.commute_Upsilon (commute_transpose (hc t s s')) t _ _).eq]

/-- The lead functions with the colour indices exchanged and the displacement reversed. -/
def flipLead (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) :
    Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ :=
  fun o R j τ α β y => Fl o R j τ β α (-y)

theorem isLeadFun_flip {X : Lie N} {a : ℤ}
    {Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    (h : YMFlow.M3.Compositions.IsLeadFun X a Fl) : YMFlow.M3.Compositions.IsLeadFun X a (flipLead Fl) := by
  obtain ⟨C, Cq, hF⟩ := h
  refine ⟨C, Cq, fun o R j τ hR => ⟨fun y => ?_, fun α β => ⟨?_, fun y hy => ?_, fun q y hy => ?_⟩⟩⟩
  · exact (commute_transpose ((hF o R j τ hR).1 (-y)).symm).symm
  · exact ((hF o R j τ hR).2 β α).1.comp contDiff_neg
  · exact ((hF o R j τ hR).2 β α).2.1 (-y) (by rwa [YMFlow.Lib.Taylor.enorm4_neg])
  · show ‖iteratedFDeriv ℝ q (fun v => Fl o R j τ β α (-v)) y‖ ≤ _
    rw [norm_iteratedFDeriv_neg]
    have := ((hF o R j τ hR).2 β α).2.2 q (-y) (by rwa [YMFlow.Lib.Taylor.enorm4_neg])
    rwa [YMFlow.Lib.Taylor.enorm4_neg] at this

/-- Kernels given by polynomials in transport frames. -/
def leadK (X : Lie N) (b : ℕ) (κ κ' : JSpace) (Λ : Fin 3 → κ.Ty → κ'.Ty → LieEnd N) : TKer N κ.Ty κ'.Ty :=
  TKer.ofFrame X (κ.sites b) (κ'.sites b) (fun t s s' => ∑ j : Fin 3, (t ^ (j : ℕ)) • Λ j s s')

/-- The values of `leadL`. -/
def lamL (b : ℕ) (κ κ' : JSpace)
    (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ) :
    Fin 3 → κ.Ty → κ'.Ty → LieEnd N := fun j s s' => Matrix.of fun α β =>
  κ.len b s * Fl (κ.dir s) R j (κ'.typ b s') α β ((κ.sites b).pos s - (κ'.sites b).pos s')

theorem leadL_eq (b : ℕ) (X : Lie N) (κ κ' : JSpace)
    (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ) :
    YMFlow.M3.Compositions.leadL b X κ κ' Fl R = leadK X b κ κ' (lamL b κ κ' Fl R) := by
  simp only [YMFlow.M3.Compositions.leadL, leadK]
  congr 1
  funext t s s' α β
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply, lamL,
    Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem leadR_eq' (b : ℕ) (X : Lie N) (κ' κ : JSpace)
    (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ) :
    YMFlow.M3.Compositions.leadR b X κ' κ Fl R = leadK X b κ' κ (fun j s' s => Matrix.of fun α β =>
      κ.len b s * Fl (κ.dir s) R j (κ'.typ b s') α β ((κ'.sites b).pos s' - (κ.sites b).pos s)) := by
  simp only [YMFlow.M3.Compositions.leadR, leadK]
  congr 1
  funext t s' s α β
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem leadK_adj (X : Lie N) (b : ℕ) (κ κ' : JSpace) (Λ : Fin 3 → κ.Ty → κ'.Ty → LieEnd N)
    (hc : ∀ j s s', Commute (Λ j s s') (adMat X)) :
    (leadK X b κ κ' Λ).adj = leadK X b κ' κ (fun j s' s => (Λ j s s')ᵀ) := by
  simp only [leadK]
  rw [ofFrame_adj]
  · simp only [Matrix.transpose_sum, Matrix.transpose_smul]
  · intro t s s'
    exact Commute.sum_left _ _ _ fun j _ => (hc j s s').smul_left _

theorem commute_lamL {X : Lie N} {a : ℤ} (b : ℕ) (κ κ' : JSpace)
    {Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    (h : YMFlow.M3.Compositions.IsLeadFun X a Fl) {R : ℝ} (hR : 2 ≤ R) (j : Fin 3) (s : κ.Ty) (s' : κ'.Ty) :
    Commute (lamL b κ κ' Fl R j s s') (adMat X) := by
  obtain ⟨C, Cq, hF⟩ := h
  have h1 : Commute (Matrix.of fun α β => Fl (κ.dir s) R j (κ'.typ b s') α β
      ((κ.sites b).pos s - (κ'.sites b).pos s')) (adMat X) := ((hF _ R j _ hR).1 _).symm
  have e : lamL b κ κ' Fl R j s s' = κ.len b s • Matrix.of fun α β => Fl (κ.dir s) R j (κ'.typ b s') α β
      ((κ.sites b).pos s - (κ'.sites b).pos s') := by
    funext α β
    simp [lamL]
  rw [e]
  exact h1.smul_left _

/-- **`leadR = (leadL Fl')*`.** -/
theorem leadR_eq {X : Lie N} {a : ℤ} (b : ℕ) (κ' κ : JSpace)
    {Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    (h : YMFlow.M3.Compositions.IsLeadFun X a Fl) {R : ℝ} (hR : 2 ≤ R) :
    YMFlow.M3.Compositions.leadR b X κ' κ Fl R = (YMFlow.M3.Compositions.leadL b X κ κ' (flipLead Fl) R).adj := by
  rw [leadL_eq, leadK_adj _ _ _ _ _ (commute_lamL b κ κ' (isLeadFun_flip h) hR), leadR_eq']
  congr 1
  funext j s' s α β
  simp only [lamL, Matrix.transpose_apply, Matrix.of_apply, flipLead, neg_sub]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ}

/-- The data of the class `O_a`: the second conjunct of `IsClassO`. -/
def CData {S S' T T' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (typ : S → T) (typ' : S' → T')
    (a : ℤ) (F : ℝ → TKer N S S') (C : ℝ) (Cq : ℕ → ℝ)
    (Fn : ℝ → Fin 3 → T → T' → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) : Prop :=
  ∀ R : ℝ, 2 ≤ R → ∀ j : Fin 3,
    (∀ s s' α β, enorm4 (dS.pos s - dS'.pos s') ≤ 1 →
      |taylorCoeff j (fun t => (F R).frame X dS dS' t s s' α β)| ≤ C * (1 + Real.log R) ^ C) ∧
    (∀ s s' α β, 1 ≤ enorm4 (dS.pos s - dS'.pos s') →
      taylorCoeff j (fun t => (F R).frame X dS dS' t s s' α β) =
        Fn R j (typ s) (typ' s') α β (dS.pos s - dS'.pos s')) ∧
    ∀ τ τ' α β, ContDiff ℝ ∞ (Fn R j τ τ' α β) ∧
      ∀ (q : ℕ) (x : Dir → ℝ), 1 ≤ enorm4 x →
        ‖iteratedFDeriv ℝ q (Fn R j τ τ' α β) x‖ ≤
          Cq q * enorm4 x ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) * (Real.log R + Real.log (2 + enorm4 x)) ^ C

theorem rpow_le_two_pow {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) (p : ℝ) : t ^ p ≤ 2 ^ |p| := by
  rcases le_total 0 p with hp | hp
  · rw [abs_of_nonneg hp]; exact Real.rpow_le_rpow (by linarith) h2 hp
  · exact (Real.rpow_le_one_of_one_le_of_nonpos h1 hp).trans (Real.one_le_rpow (by norm_num) (abs_nonneg p))

/-- The constant of the bound near the origin. -/
def nearK (P0 : ℝ) (a : ℤ) (C : ℝ) : ℝ := P0 * 2 ^ (|(a : ℝ) - 4| + 4) * 2 ^ C

theorem two_rpow_abs_le (a : ℤ) (j : Fin 3) (q : ℕ) :
    (2 : ℝ) ^ |(a : ℝ) - 4 + 2 * (j : ℕ) - q| ≤ 2 ^ (|(a : ℝ) - 4 - q| + 4) := by
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hj : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : (j : ℕ) ≤ 2)
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  calc |(a : ℝ) - 4 + 2 * (j : ℕ) - q| = |((a : ℝ) - 4 - q) + 2 * (j : ℕ)| := by ring_nf
    _ ≤ |(a : ℝ) - 4 - q| + |2 * ((j : ℕ) : ℝ)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * ((j : ℕ) : ℝ) by positivity)]; linarith

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ} {S S' S₀ : Type}

theorem eval_add (F F' : TKer N S S') (t : ℝ) (s : S) (s' : S') :
    (F + F').eval t s s' = F.eval t s s' + F'.eval t s s' := by
  simp only [TKer.eval, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem frame_add (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F F' : TKer N S S') (t : ℝ) (s : S)
    (s' : S') : (F + F').frame X dS dS' t s s' = F.frame X dS dS' t s s' + F'.frame X dS dS' t s s' := by
  simp only [TKer.frame, eval_add, Matrix.mul_add]

theorem commColourX_add {X : Lie N} {F F' : TKer N S S'} (h : F.CommColourX X) (h' : F'.CommColourX X) :
    (F + F').CommColourX X := by
  intro n s s'
  simp only [Pi.add_apply, Matrix.mul_add, Matrix.add_mul, h n s s', h' n s s']

theorem commMagnetic_add {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F F' : TKer N S S'}
    (h : F.CommMagnetic X dS dS') (h' : F'.CommMagnetic X dS dS') : (F + F').CommMagnetic X dS dS' := by
  intro u hu n s s' α β
  have hn : (n : ℕ) ≤ 2 := by omega
  have := congrFun (congrFun (YMFlow.Lib.Taylor.tcM_add_Scaling (((YMFlow.Lib.Torus.smM_magPhase X ((u 0 : ℝ) * dS.pos s 1)).mul
    (YMFlow.Lib.Taylor.smM_eval F (dS.shift u s) (dS'.shift u s'))).mul (YMFlow.Lib.Torus.smM_magPhase X (-((u 0 : ℝ) * dS'.pos s' 1))))
    (((YMFlow.Lib.Torus.smM_magPhase X ((u 0 : ℝ) * dS.pos s 1)).mul (YMFlow.Lib.Taylor.smM_eval F' (dS.shift u s) (dS'.shift u s'))).mul
    (YMFlow.Lib.Torus.smM_magPhase X (-((u 0 : ℝ) * dS'.pos s' 1)))) hn) α) β
  simp only [YMFlow.Lib.Taylor.tcM_Scaling, Matrix.add_apply] at this
  simp only [eval_add, Matrix.mul_add, Matrix.add_mul, Pi.add_apply, Matrix.add_apply]
  rw [this, h u hu n s s' α β, h' u hu n s s' α β]

theorem taylorCoeff_frame_add (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F F' : TKer N S S') (j : Fin 3)
    (s : S) (s' : S') (α β : LieIdx N) :
    taylorCoeff j (fun t => (F + F').frame X dS dS' t s s' α β) =
      taylorCoeff j (fun t => F.frame X dS dS' t s s' α β) + taylorCoeff j (fun t => F'.frame X dS dS' t s s' α β) := by
  simp only [frame_add, Matrix.add_apply]
  exact YMFlow.Lib.Taylor.taylorCoeff_add (YMFlow.Lib.Taylor.smM_frame X dS dS' F s s' α β) (YMFlow.Lib.Taylor.smM_frame X dS dS' F' s s' α β) (by omega)

/-- **Congruence**: only `R ≥ 2` matters. -/
theorem isClassO_congr {T T' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {typ : S → T}
    {typ' : S' → T'} {a : ℤ} {F G : ℝ → TKer N S S'} (h : ∀ R : ℝ, 2 ≤ R → F R = G R)
    (hF : IsClassO X dS dS' typ typ' a F) : IsClassO X dS dS' typ typ' a G := by
  obtain ⟨hc, C, Cq, Fn, hd⟩ := hF
  refine ⟨fun R hR => h R hR ▸ hc R hR, C, Cq, Fn, fun R hR j => ?_⟩
  rw [← h R hR]
  exact hd R hR j

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow

/-- Comparable positive numbers have comparable powers. -/
theorem rpow_le_of_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {r : ℝ} (hr : 0 < r) (h1 : x ≤ r * y)
    (h2 : y ≤ r * x) (p : ℝ) : x ^ p ≤ r ^ |p| * y ^ p := by
  rcases le_total 0 p with hp | hp
  · rw [abs_of_nonneg hp, ← Real.mul_rpow hr.le hy.le]
    exact Real.rpow_le_rpow hx.le h1 hp
  · have h3 : y / r ≤ x := by rw [div_le_iff₀ hr]; linarith
    calc x ^ p ≤ (y / r) ^ p := Real.rpow_le_rpow_of_nonpos (by positivity) h3 hp
      _ = r ^ |p| * y ^ p := by
        rw [Real.div_rpow hy.le hr.le, abs_of_nonpos hp, Real.rpow_neg hr.le]
        field_simp

/-- At `‖v‖ ≥ 1`, `enorm4 v ^ p ≤ 2^|p| W(v)^p`. -/
theorem enorm4_rpow_le {v : Dir → ℝ} (hv : 1 ≤ ‖v‖) (p : ℝ) : enorm4 v ^ p ≤ 2 ^ |p| * YMFlow.Lib.Series.Wt v ^ p := by
  have h1 := YMFlow.Lib.Poly.norm_le_enorm4 v
  have h2 := YMFlow.Lib.Poly.enorm4_le v
  exact rpow_le_of_ratio (by linarith) (YMFlow.Lib.Series.Wt_pos v) (by norm_num) (by simp only [YMFlow.Lib.Series.Wt]; linarith)
    (by simp only [YMFlow.Lib.Series.Wt]; linarith) p

/-- At `enorm4 v ≥ 1`, `W(v)^p ≤ 2^|p| enorm4 v^p`. -/
theorem Wt_rpow_le_enorm4 {v : Dir → ℝ} (hv : 1 ≤ enorm4 v) (p : ℝ) : YMFlow.Lib.Series.Wt v ^ p ≤ 2 ^ |p| * enorm4 v ^ p := by
  have h1 := YMFlow.Lib.Poly.norm_le_enorm4 v
  have h2 := YMFlow.Lib.Poly.enorm4_le v
  exact rpow_le_of_ratio (YMFlow.Lib.Series.Wt_pos v) (by linarith) (by norm_num) (by simp only [YMFlow.Lib.Series.Wt]; linarith)
    (by simp only [YMFlow.Lib.Series.Wt]; linarith) p

theorem log_two_add_le (t : ℝ) (ht : 0 ≤ t) : Real.log (2 + 2 * t) ≤ 2 * Real.log (2 + t) := by
  rw [show 2 * Real.log (2 + t) = Real.log ((2 + t) ^ 2) by
    rw [Real.log_pow]; push_cast; ring]
  exact Real.log_le_log (by linarith) (by nlinarith)

/-- The logarithmic weight of `O_a` against `L_R`. -/
theorem logw_le_LRw {R : ℝ} (hR : 2 ≤ R) (v : Dir → ℝ) :
    Real.log R + Real.log (2 + enorm4 v) ≤ 2 * YMFlow.Lib.Series.LRw R v := by
  have hlR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have h1 : Real.log (2 + enorm4 v) ≤ Real.log (2 + 2 * ‖v‖) :=
    Real.log_le_log (by linarith [YMFlow.Lib.Misc.enorm4_nonneg v]) (by linarith [YMFlow.Lib.Poly.enorm4_le v])
  have h2 := log_two_add_le ‖v‖ (norm_nonneg v)
  simp only [YMFlow.Lib.Series.LRw]
  linarith

theorem LRw_le_logw (R : ℝ) (v : Dir → ℝ) : YMFlow.Lib.Series.LRw R v ≤ Real.log R + Real.log (2 + enorm4 v) := by
  simp only [YMFlow.Lib.Series.LRw]
  have := YMFlow.Lib.Poly.norm_le_enorm4 v
  have := Real.log_le_log (by linarith [norm_nonneg v]) (by linarith : 2 + ‖v‖ ≤ 2 + enorm4 v)
  linarith

theorem one_le_logw {R : ℝ} (hR : 2 ≤ R) (v : Dir → ℝ) : 1 ≤ Real.log R + Real.log (2 + enorm4 v) :=
  (YMFlow.Lib.Series.one_le_LRw hR v).trans (LRw_le_logw R v)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ}

/-- **Normalization of the constants.** -/
theorem cdata_norm {S S' T T' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {typ : S → T}
    {typ' : S' → T'} {a : ℤ} {F : ℝ → TKer N S S'} {C : ℝ} {Cq : ℕ → ℝ}
    {Fn : ℝ → Fin 3 → T → T' → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ} (h : CData X dS dS' typ typ' a F C Cq Fn) :
    CData X dS dS' typ typ' a F (max C 1) (fun q => max (Cq q) 0) Fn := by
  intro R hR j
  obtain ⟨h1, h2, h3⟩ := h R hR j
  have hP := YMFlow.Lib.Taylor.one_le_one_add_log hR
  refine ⟨fun s s' α β hs => (h1 s s' α β hs).trans ?_, h2, fun τ τ' α β => ⟨(h3 τ τ' α β).1, fun q x hx => ?_⟩⟩
  · calc C * (1 + Real.log R) ^ C ≤ max C 1 * (1 + Real.log R) ^ C :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ max C 1 * (1 + Real.log R) ^ (max C 1) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hP (le_max_left _ _)) (by positivity)
  · refine ((h3 τ τ' α β).2 q x hx).trans ?_
    have hL := one_le_logw hR x
    have hE := Real.rpow_pos_of_pos (by linarith : 0 < enorm4 x) ((a : ℝ) - 4 + 2 * (j : ℕ) - q)
    calc Cq q * enorm4 x ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) * (Real.log R + Real.log (2 + enorm4 x)) ^ C
        ≤ max (Cq q) 0 * enorm4 x ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) *
          (Real.log R + Real.log (2 + enorm4 x)) ^ C :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le)
            (Real.rpow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _))
          (mul_nonneg (le_max_right _ _) hE.le)

/-- **Normalized data of a class.** -/
theorem isClassO_data {S S' T T' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {typ : S → T}
    {typ' : S' → T'} {a : ℤ} {F : ℝ → TKer N S S'} (h : IsClassO X dS dS' typ typ' a F) :
    ∃ C Cq Fn, 1 ≤ C ∧ (∀ q, 0 ≤ Cq q) ∧ CData X dS dS' typ typ' a F C Cq Fn := by
  obtain ⟨_, C, Cq, Fn, hd⟩ := h
  exact ⟨max C 1, fun q => max (Cq q) 0, Fn, le_max_right _ _, fun q => le_max_right _ _, cdata_norm hd⟩

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ} {S S' S₀ : Type}

/-- **The sum of two families of the class.** -/
theorem isClassO_add {T T' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {typ : S → T}
    {typ' : S' → T'} {a : ℤ} {F G : ℝ → TKer N S S'} (hF : IsClassO X dS dS' typ typ' a F)
    (hG : IsClassO X dS dS' typ typ' a G) : IsClassO X dS dS' typ typ' a (fun R => F R + G R) := by
  obtain ⟨C₁, Cq₁, Fn₁, hC₁, hCq₁, h₁⟩ := isClassO_data hF
  obtain ⟨C₂, Cq₂, Fn₂, hC₂, hCq₂, h₂⟩ := isClassO_data hG
  refine ⟨fun R hR => ⟨commMagnetic_add (hF.1 R hR).1 (hG.1 R hR).1, commColourX_add (hF.1 R hR).2
    (hG.1 R hR).2⟩, C₁ + C₂, fun q => Cq₁ q + Cq₂ q, fun R j τ τ' α β v => Fn₁ R j τ τ' α β v + Fn₂ R j τ τ' α β v,
    fun R hR j => ?_⟩
  obtain ⟨n₁, e₁, d₁⟩ := h₁ R hR j
  obtain ⟨n₂, e₂, d₂⟩ := h₂ R hR j
  have hP := YMFlow.Lib.Taylor.one_le_one_add_log hR
  refine ⟨fun s s' α β hs => ?_, fun s s' α β hs => ?_, fun τ τ' α β => ⟨(d₁ τ τ' α β).1.add (d₂ τ τ' α β).1,
    fun q x hx => ?_⟩⟩
  · rw [taylorCoeff_frame_add]
    refine (abs_add_le _ _).trans ?_
    have h1 := Real.rpow_le_rpow_of_exponent_le hP (by linarith : C₁ ≤ C₁ + C₂)
    have h2 := Real.rpow_le_rpow_of_exponent_le hP (by linarith : C₂ ≤ C₁ + C₂)
    have := add_le_add (n₁ s s' α β hs) (n₂ s s' α β hs)
    nlinarith
  · rw [taylorCoeff_frame_add, e₁ s s' α β hs, e₂ s s' α β hs]
  · beta_reduce
    rw [show (fun v => Fn₁ R j τ τ' α β v + Fn₂ R j τ τ' α β v) = Fn₁ R j τ τ' α β + Fn₂ R j τ τ' α β from rfl,
      iteratedFDeriv_add_apply ((d₁ τ τ' α β).1.contDiffAt.of_le (by exact_mod_cast le_top))
      ((d₂ τ τ' α β).1.contDiffAt.of_le (by exact_mod_cast le_top))]
    refine (norm_add_le _ _).trans ?_
    have hL := one_le_logw hR x
    have h1 := Real.rpow_le_rpow_of_exponent_le hL (by linarith : C₁ ≤ C₁ + C₂)
    have h2 := Real.rpow_le_rpow_of_exponent_le hL (by linarith : C₂ ≤ C₁ + C₂)
    have hE := Real.rpow_pos_of_pos (by linarith : 0 < enorm4 x) ((a : ℝ) - 4 + 2 * (j : ℕ) - q)
    have k1 := (d₁ τ τ' α β).2 q x hx
    have k2 := (d₂ τ τ' α β).2 q x hx
    have := hCq₁ q
    have := hCq₂ q
    calc ‖iteratedFDeriv ℝ q (Fn₁ R j τ τ' α β) x‖ + ‖iteratedFDeriv ℝ q (Fn₂ R j τ τ' α β) x‖
        ≤ Cq₁ q * enorm4 x ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) *
            (Real.log R + Real.log (2 + enorm4 x)) ^ (C₁ + C₂) +
          Cq₂ q * enorm4 x ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) *
            (Real.log R + Real.log (2 + enorm4 x)) ^ (C₁ + C₂) := by
          gcongr
          · exact k1.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
          · exact k2.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring

/-- **Monotonicity in `a`.** -/
theorem isClassO_mono {T T' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {typ : S → T}
    {typ' : S' → T'} {a a' : ℤ} (haa : a ≤ a') {F : ℝ → TKer N S S'} (hF : IsClassO X dS dS' typ typ' a F) :
    IsClassO X dS dS' typ typ' a' F := by
  obtain ⟨C, Cq, Fn, _, hCq, h⟩ := isClassO_data hF
  refine ⟨hF.1, C, Cq, Fn, fun R hR j => ?_⟩
  obtain ⟨n, e, d⟩ := h R hR j
  refine ⟨n, e, fun τ τ' α β => ⟨(d τ τ' α β).1, fun q x hx => ((d τ τ' α β).2 q x hx).trans ?_⟩⟩
  have hL := one_le_logw hR x
  have := hCq q
  have ha : (a : ℝ) ≤ a' := by exact_mod_cast haa
  have := Real.rpow_le_rpow_of_exponent_le hx (by linarith :
    (a : ℝ) - 4 + 2 * (j : ℕ) - q ≤ (a' : ℝ) - 4 + 2 * (j : ℕ) - q)
  have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log R + Real.log (2 + enorm4 x)) C
  gcongr

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow

theorem one_add_log_le_LRw {R : ℝ} (hR : 2 ≤ R) (v : Dir → ℝ) : 1 + Real.log R ≤ 2 * YMFlow.Lib.Series.LRw R v := by
  have hlR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have h1 := YMFlow.Lib.Series.one_le_LRw hR v
  have h2 : Real.log 2 ≤ Real.log (2 + ‖v‖) := Real.log_le_log (by norm_num) (by linarith [norm_nonneg v])
  have h3 : 1 / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  simp only [YMFlow.Lib.Series.LRw] at h1 ⊢
  nlinarith

/-- The bump `ψ`: one on `‖v‖ ≤ 2`, zero for `‖v‖ ≥ 3`. -/
def psiB : ContDiffBump (0 : Dir → ℝ) := ⟨2, 3, by norm_num, by norm_num⟩

/-- `χ = 1 - ψ`. -/
def chi (v : Dir → ℝ) : ℝ := 1 - psiB v

theorem contDiff_psi : ContDiff ℝ ∞ (fun v => psiB v) := psiB.contDiff

theorem contDiff_chi : ContDiff ℝ ∞ chi := contDiff_const.sub psiB.contDiff

theorem psi_eq_zero {v : Dir → ℝ} (h : 3 ≤ ‖v‖) : psiB v = 0 :=
  psiB.zero_of_le_dist (by rw [dist_zero_right]; exact h)

theorem chi_eventually_zero {v : Dir → ℝ} (h : ‖v‖ < 2) : chi =ᶠ[nhds v] fun _ => 0 := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa using h : v ∈ Metric.ball (0 : Dir → ℝ) 2)] with w hw
  simp only [chi]
  rw [psiB.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)]
  ring

theorem psi_eventually_zero {v : Dir → ℝ} (h : 3 < ‖v‖) : (fun w => psiB w) =ᶠ[nhds v] fun _ => 0 := by
  have : v ∈ (Metric.closedBall (0 : Dir → ℝ) 3)ᶜ := by simpa using h
  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds this] with w hw
  exact psi_eq_zero (by simp at hw; linarith)

theorem abs_chi_le (v : Dir → ℝ) : |chi v| ≤ 1 := by
  simp only [chi]
  rw [abs_le]
  constructor <;> linarith [psiB.nonneg (x := v), psiB.le_one (x := v)]

theorem abs_psi_le (v : Dir → ℝ) : |psiB v| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [psiB.nonneg (x := v), psiB.le_one (x := v)]

theorem iteratedFDeriv_eventually_zero {f : (Dir → ℝ) → ℝ} {v : Dir → ℝ} (h : f =ᶠ[nhds v] fun _ => 0)
    (q : ℕ) : iteratedFDeriv ℝ q f v = 0 := by
  rw [(h.iteratedFDeriv ℝ q).eq_of_nhds]
  simp

/-- The derivatives of `χ`, with the weight `W^{-i}`. -/
theorem chi_bound : ∃ A : ℕ → ℝ, (∀ i, 0 ≤ A i) ∧
    ∀ i v, ‖iteratedFDeriv ℝ i chi v‖ ≤ A i * YMFlow.Lib.Series.Wt v ^ ((0 : ℝ) - i) := by
  choose B hB using fun m => YMFlow.Lib.Taylor.deriv_bound_of_compact contDiff_psi psiB.hasCompactSupport m
  refine ⟨fun i => if i = 0 then 1 else |B i| * 4 ^ i, fun i => by dsimp only; split_ifs <;> positivity,
    fun i v => ?_⟩
  dsimp only
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    simp only [if_true, CharP.cast_eq_zero, sub_zero, Real.rpow_zero, mul_one,
      norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact abs_chi_le v
  · rw [if_neg hi.ne']
    by_cases hv : 3 < ‖v‖
    · have : chi =ᶠ[nhds v] (fun _ => 1) - fun w => psiB w := Filter.Eventually.of_forall fun w => rfl
      rw [(this.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_sub_apply contDiffAt_const
        (psiB.contDiff.contDiffAt), iteratedFDeriv_const_of_ne hi.ne', iteratedFDeriv_eventually_zero
        (psi_eventually_zero hv)]
      simp only [Pi.zero_apply, sub_zero, norm_zero]
      exact mul_nonneg (by positivity) (YMFlow.Lib.Series.Wt_rpow_pos _ _).le
    · replace hv := not_lt.mp hv
      have e : chi = (fun _ => 1) - fun w => psiB w := rfl
      rw [e, iteratedFDeriv_sub_apply contDiffAt_const (psiB.contDiff.contDiffAt),
        iteratedFDeriv_const_of_ne hi.ne']
      simp only [Pi.zero_apply, zero_sub, norm_neg]
      have hW : YMFlow.Lib.Series.Wt v ≤ 4 := by simp only [YMFlow.Lib.Series.Wt]; linarith
      have h4 : 1 ≤ 4 ^ (i : ℝ) * YMFlow.Lib.Series.Wt v ^ ((0 : ℝ) - i) := by
        rw [zero_sub, Real.rpow_neg (YMFlow.Lib.Series.Wt_pos v).le, ← div_eq_mul_inv, one_le_div (YMFlow.Lib.Series.Wt_rpow_pos _ v)]
        exact Real.rpow_le_rpow (YMFlow.Lib.Series.Wt_pos v).le hW (Nat.cast_nonneg i)
      calc ‖iteratedFDeriv ℝ i (fun w => psiB w) v‖ ≤ |B i| := (hB i v).trans (le_abs_self _)
        _ ≤ |B i| * (4 ^ (i : ℝ) * YMFlow.Lib.Series.Wt v ^ ((0 : ℝ) - i)) := le_mul_of_one_le_right (abs_nonneg _) h4
        _ = |B i| * 4 ^ i * YMFlow.Lib.Series.Wt v ^ (-(i : ℝ)) := by rw [Real.rpow_natCast, zero_sub]; ring

/-- The bounds of `O_a` at `|v| ≥ 1`. -/
def EBound (e C R : ℝ) (Cq : ℕ → ℝ) (f : (Dir → ℝ) → ℝ) : Prop :=
  ∀ (q : ℕ) (v : Dir → ℝ), 1 ≤ enorm4 v → ‖iteratedFDeriv ℝ q f v‖ ≤
    Cq q * enorm4 v ^ (e - q) * (Real.log R + Real.log (2 + enorm4 v)) ^ C

/-- The constants of `χf`. -/
def chiK (A Cq : ℕ → ℝ) (e C : ℝ) (q : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * A i * (Cq (q - i) * 2 ^ |e - ↑(q - i)| * 2 ^ C)

/-- The constants of `ψf`. -/
def psiK (B Cq : ℕ → ℝ) (e e' : ℝ) (q : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * B i * (Cq (q - i) * 6 ^ |e - ↑(q - i)|)) * 6 ^ |e' - q|

theorem rpow_six_le {t : ℝ} (h1 : 1 ≤ t) (h6 : t ≤ 6) (p : ℝ) : t ^ p ≤ 6 ^ |p| := by
  rcases le_total 0 p with hp | hp
  · rw [abs_of_nonneg hp]; exact Real.rpow_le_rpow (by linarith) h6 hp
  · exact (Real.rpow_le_one_of_one_le_of_nonpos h1 hp).trans (Real.one_le_rpow (by norm_num) (abs_nonneg p))

theorem one_le_six_mul_rpow {t : ℝ} (h1 : 1 ≤ t) (h6 : t ≤ 6) (p : ℝ) : 1 ≤ 6 ^ |p| * t ^ p := by
  have := rpow_six_le h1 h6 (-p)
  rw [Real.rpow_neg (by linarith), abs_neg] at this
  have hp : 0 < t ^ p := Real.rpow_pos_of_pos (by linarith) p
  rw [inv_le_iff_one_le_mul₀' hp] at this
  linarith

/-- **`ψf` has the bounds of every class.** -/
theorem ebound_psi_mul {e e' C R : ℝ} {Cq : ℕ → ℝ} {f : (Dir → ℝ) → ℝ} (hR : 2 ≤ R)
    (hCq : ∀ q, 0 ≤ Cq q) (hf : ContDiff ℝ ∞ f) (hb : EBound e C R Cq f) {B : ℕ → ℝ} (hB0 : ∀ i, 0 ≤ B i)
    (hB : ∀ i v, ‖iteratedFDeriv ℝ i (fun w => psiB w) v‖ ≤ B i) :
    EBound e' C R (psiK B Cq e e') (fun v => psiB v * f v) := by
  intro q v hv
  have hL0 : 0 ≤ (Real.log R + Real.log (2 + enorm4 v)) ^ C :=
    Real.rpow_nonneg (by linarith [one_le_logw hR v]) C
  by_cases h3 : 3 < ‖v‖
  · have h0 : (fun v => psiB v * f v) =ᶠ[nhds v] fun _ => 0 := by
      filter_upwards [psi_eventually_zero h3] with w hw
      rw [hw, zero_mul]
    rw [iteratedFDeriv_eventually_zero h0, norm_zero]
    refine mul_nonneg (mul_nonneg ?_ (Real.rpow_nonneg (YMFlow.Lib.Misc.enorm4_nonneg v) _)) hL0
    refine mul_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
    have := hB0 i; have := hCq (q - i); positivity
  replace h3 := not_lt.mp h3
  have h6 : enorm4 v ≤ 6 := by linarith [YMFlow.Lib.Poly.enorm4_le v]
  refine (norm_iteratedFDeriv_mul_le contDiff_psi hf v (by exact_mod_cast le_top)).trans ?_
  have hs : ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w => psiB w) v‖ *
      ‖iteratedFDeriv ℝ (q - i) f v‖ ≤ (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * B i *
        (Cq (q - i) * 6 ^ |e - ↑(q - i)|)) * (Real.log R + Real.log (2 + enorm4 v)) ^ C := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hb (q - i) v hv
    have h2 := rpow_six_le hv h6 (e - ↑(q - i))
    calc (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w => psiB w) v‖ * ‖iteratedFDeriv ℝ (q - i) f v‖
        ≤ (q.choose i : ℝ) * B i * (Cq (q - i) * 6 ^ |e - ↑(q - i)| *
          (Real.log R + Real.log (2 + enorm4 v)) ^ C) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hB i v) (by positivity)) (h1.trans ?_)
            (norm_nonneg _) (by have := hB0 i; positivity)
          gcongr
          exact hCq _
      _ = _ := by ring
  refine hs.trans ?_
  have h7 := one_le_six_mul_rpow hv h6 (e' - q)
  have hS : 0 ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * B i * (Cq (q - i) * 6 ^ |e - ↑(q - i)|) :=
    Finset.sum_nonneg fun i _ => by have := hB0 i; have := hCq (q - i); positivity
  simp only [psiK]
  calc (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * B i * (Cq (q - i) * 6 ^ |e - ↑(q - i)|)) *
        (Real.log R + Real.log (2 + enorm4 v)) ^ C
      ≤ (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * B i * (Cq (q - i) * 6 ^ |e - ↑(q - i)|)) *
        (6 ^ |e' - q| * enorm4 v ^ (e' - q)) * (Real.log R + Real.log (2 + enorm4 v)) ^ C := by
        rw [mul_assoc _ (6 ^ |e' - q| * _)]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hL0 h7) hS
    _ = _ := by ring

/-- The bump `φ`: one on `‖v‖ ≤ ⅙`, zero for `‖v‖ ≥ ⅓`. -/
def phiB : ContDiffBump (0 : Dir → ℝ) := ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩

theorem contDiff_phi : ContDiff ℝ ∞ (fun v => phiB v) := phiB.contDiff

/-- A bound of the derivatives of `φ`. -/
def phiK (q : ℕ) : ℝ := |Classical.choose (YMFlow.Lib.Taylor.deriv_bound_of_compact contDiff_phi phiB.hasCompactSupport q)|

theorem phiK_spec (q : ℕ) (v : Dir → ℝ) : ‖iteratedFDeriv ℝ q (fun v => phiB v) v‖ ≤ phiK q :=
  (Classical.choose_spec (YMFlow.Lib.Taylor.deriv_bound_of_compact contDiff_phi phiB.hasCompactSupport q) v).trans (le_abs_self _)

theorem phiK_nonneg (q : ℕ) : 0 ≤ phiK q := abs_nonneg _

/-- `Σ_k E_k φ(v - (c₀ - k))`. -/
def dsum (c₀ : Dir → ℝ) (E : Pt ℤ → ℝ) (v : Dir → ℝ) : ℝ := ∑' k : Pt ℤ, E k * phiB (v - (c₀ - ptR k))

theorem one_le_norm_ptR_sub {k k' : Pt ℤ} (h : k ≠ k') : 1 ≤ ‖ptR k - ptR k'‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have h1 : (1 : ℝ) ≤ |(k i : ℝ) - k' i| := by
    have : (1 : ℤ) ≤ |k i - k' i| := Int.one_le_abs (sub_ne_zero.mpr hi)
    exact_mod_cast this
  refine h1.trans ?_
  have := norm_le_pi_norm (ptR k - ptR k') i
  simpa [ptR, Real.norm_eq_abs] using this

theorem phi_zero {x : Dir → ℝ} (h : 1 / 3 ≤ ‖x‖) : phiB x = 0 :=
  phiB.zero_of_le_dist (by rw [dist_zero_right]; exact h)

theorem iteratedFDeriv_phi_zero {x : Dir → ℝ} (h : 1 / 3 < ‖x‖) (q : ℕ) :
    iteratedFDeriv ℝ q (fun v => phiB v) x = 0 := by
  have hw : x ∉ tsupport (fun v => phiB v) := by
    rw [phiB.tsupport_eq, Metric.mem_closedBall, dist_zero_right, not_le]
    exact h
  by_contra hne
  exact hw (support_iteratedFDeriv_subset q (Function.mem_support.mpr hne))

theorem iteratedFDeriv_phi_term (a : ℝ) (c : Dir → ℝ) (q : ℕ) (v : Dir → ℝ) :
    iteratedFDeriv ℝ q (fun v => a * phiB (v - c)) v = a • iteratedFDeriv ℝ q (fun v => phiB v) (v - c) := by
  have e : (fun v => a * phiB (v - c)) = fun v => a • (fun w => phiB w) (v - c) := rfl
  have hP : ContDiff ℝ ∞ (fun v => (fun w => phiB w) (v - c)) := contDiff_phi.comp (contDiff_id.sub contDiff_const)
  rw [e, iteratedFDeriv_const_smul_apply' (hP.contDiffAt.of_le (by exact_mod_cast le_top))]
  have hsub := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun w => phiB w) q c v
  beta_reduce
  rw [hsub]

theorem dsum_lattice (c₀ : Dir → ℝ) (E : Pt ℤ → ℝ) (k₀ : Pt ℤ) : dsum c₀ E (c₀ - ptR k₀) = E k₀ := by
  simp only [dsum]
  rw [tsum_eq_single k₀ fun k hk => by
    rw [phi_zero, mul_zero]
    rw [show c₀ - ptR k₀ - (c₀ - ptR k) = ptR k - ptR k₀ by abel]
    exact le_trans (by norm_num) (one_le_norm_ptR_sub hk)]
  rw [sub_self, phiB.one_of_mem_closedBall (Metric.mem_closedBall_self phiB.rIn_pos.le), mul_one]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ}

/-- **The extension** of `F̂_j(s',·)` from the sites of the type of `r`, with the function `fn` of the class. -/
def ext (X : Lie N) (b : ℕ) (κ₀ κ' : JSpace) (F : TKer N κ₀.Ty κ'.Ty) (j : ℕ) (fn : (Dir → ℝ) → ℝ) (s' : κ₀.Ty)
    (r : κ'.Ty) (γ β : LieIdx N) (v : Dir → ℝ) : ℝ :=
  chi v * fn v + dsum ((κ₀.sites b).pos s' - (κ'.sites b).pos r) (fun k =>
    YMFlow.Lib.Taylor.fc X (κ₀.sites b) (κ'.sites b) F j s' ((κ'.sites b).shift k r) γ β -
      chi ((κ₀.sites b).pos s' - (κ'.sites b).pos r - ptR k) *
        fn ((κ₀.sites b).pos s' - (κ'.sites b).pos r - ptR k)) v

/-- The extensions of the coefficients of a family of the class. -/
def extG (X : Lie N) (b : ℕ) (κ₀ κ' : JSpace) (F : ℝ → TKer N κ₀.Ty κ'.Ty)
    (Fn : ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N →
      (Dir → ℝ) → ℝ) (R : ℝ) (k : Fin 3) (s' : κ₀.Ty) (r : κ'.Ty) (γ β : LieIdx N) : (Dir → ℝ) → ℝ :=
  ext X b κ₀ κ' (F R) k (Fn R k (κ₀.typ b s') (κ'.typ b r) γ β) s' r γ β

theorem log_two_add_enorm4_le {v : Dir → ℝ} (h : enorm4 v ≤ 6) (R : ℝ) (hR : 2 ≤ R) :
    Real.log R + Real.log (2 + enorm4 v) ≤ 7 * (1 + Real.log R) := by
  have hlR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have := Real.log_le_sub_one_of_pos (by linarith [YMFlow.Lib.Misc.enorm4_nonneg v] : 0 < 2 + enorm4 v)
  linarith

/-- The constants of the extension. -/
def extK (A Cq : ℕ → ℝ) (e C C0 : ℝ) (q : ℕ) : ℝ :=
  chiK A Cq e C q + (C0 + Cq 0 * 6 ^ |e| * 7 ^ C) * 2 ^ C * phiK q * 6 ^ |e - q|

theorem extK_nonneg {A Cq : ℕ → ℝ} (hA0 : ∀ i, 0 ≤ A i) (hCq : ∀ q, 0 ≤ Cq q) (e : ℝ) {C C0 : ℝ}
    (hC0 : 0 ≤ C0) (q : ℕ) : 0 ≤ extK A Cq e C C0 q := by
  have h1 : 0 ≤ chiK A Cq e C q := Finset.sum_nonneg fun i _ => by
    have := hA0 i; have := hCq (q - i); positivity
  have := hCq 0
  have := phiK_nonneg q
  simp only [extK]
  positivity

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ} {S S' : Type}

theorem taylorCoeff_frame_sub (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F F' : TKer N S S') (j : Fin 3)
    (s : S) (s' : S') (α β : LieIdx N) :
    taylorCoeff j (fun t => (F - F').frame X dS dS' t s s' α β) =
      taylorCoeff j (fun t => F.frame X dS dS' t s s' α β) - taylorCoeff j (fun t => F'.frame X dS dS' t s s' α β) := by
  simp only [YMFlow.Lib.Gaussian.frame_sub, Matrix.sub_apply]
  exact YMFlow.Lib.Taylor.taylorCoeff_sub (YMFlow.Lib.Taylor.smM_frame X dS dS' F s s' α β) (YMFlow.Lib.Taylor.smM_frame X dS dS' F' s s' α β) (by omega)

/-- **The difference of two families of the class.** -/
theorem isClassO_sub {T T' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {typ : S → T}
    {typ' : S' → T'} {a : ℤ} {F G : ℝ → TKer N S S'} (hF : IsClassO X dS dS' typ typ' a F)
    (hG : IsClassO X dS dS' typ typ' a G) : IsClassO X dS dS' typ typ' a (fun R => F R - G R) := by
  obtain ⟨C₁, Cq₁, Fn₁, hC₁, hCq₁, h₁⟩ := isClassO_data hF
  obtain ⟨C₂, Cq₂, Fn₂, hC₂, hCq₂, h₂⟩ := isClassO_data hG
  refine ⟨fun R hR => ⟨YMFlow.Lib.Torus.commMagnetic_sub (hF.1 R hR).1 (hG.1 R hR).1, YMFlow.Lib.Misc.commColourX_sub (hF.1 R hR).2
    (hG.1 R hR).2⟩, C₁ + C₂, fun q => Cq₁ q + Cq₂ q, fun R j τ τ' α β v => Fn₁ R j τ τ' α β v - Fn₂ R j τ τ' α β v,
    fun R hR j => ?_⟩
  obtain ⟨n₁, e₁, d₁⟩ := h₁ R hR j
  obtain ⟨n₂, e₂, d₂⟩ := h₂ R hR j
  have hP := YMFlow.Lib.Taylor.one_le_one_add_log hR
  refine ⟨fun s s' α β hs => ?_, fun s s' α β hs => ?_, fun τ τ' α β => ⟨(d₁ τ τ' α β).1.sub (d₂ τ τ' α β).1,
    fun q x hx => ?_⟩⟩
  · rw [taylorCoeff_frame_sub]
    refine (abs_sub _ _).trans ?_
    have h1 := Real.rpow_le_rpow_of_exponent_le hP (by linarith : C₁ ≤ C₁ + C₂)
    have h2 := Real.rpow_le_rpow_of_exponent_le hP (by linarith : C₂ ≤ C₁ + C₂)
    have := add_le_add (n₁ s s' α β hs) (n₂ s s' α β hs)
    nlinarith
  · rw [taylorCoeff_frame_sub, e₁ s s' α β hs, e₂ s s' α β hs]
  · beta_reduce
    rw [show (fun v => Fn₁ R j τ τ' α β v - Fn₂ R j τ τ' α β v) = Fn₁ R j τ τ' α β - Fn₂ R j τ τ' α β from rfl,
      iteratedFDeriv_sub_apply ((d₁ τ τ' α β).1.contDiffAt.of_le (by exact_mod_cast le_top))
      ((d₂ τ τ' α β).1.contDiffAt.of_le (by exact_mod_cast le_top))]
    refine (norm_sub_le _ _).trans ?_
    have hL := one_le_logw hR x
    have h1 := Real.rpow_le_rpow_of_exponent_le hL (by linarith : C₁ ≤ C₁ + C₂)
    have h2 := Real.rpow_le_rpow_of_exponent_le hL (by linarith : C₂ ≤ C₁ + C₂)
    have hE := Real.rpow_pos_of_pos (by linarith : 0 < enorm4 x) ((a : ℝ) - 4 + 2 * (j : ℕ) - q)
    have k1 := (d₁ τ τ' α β).2 q x hx
    have k2 := (d₂ τ τ' α β).2 q x hx
    have := hCq₁ q
    have := hCq₂ q
    calc ‖iteratedFDeriv ℝ q (Fn₁ R j τ τ' α β) x‖ + ‖iteratedFDeriv ℝ q (Fn₂ R j τ τ' α β) x‖
        ≤ Cq₁ q * enorm4 x ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) *
            (Real.log R + Real.log (2 + enorm4 x)) ^ (C₁ + C₂) +
          Cq₂ q * enorm4 x ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) *
            (Real.log R + Real.log (2 + enorm4 x)) ^ (C₁ + C₂) := by
          gcongr
          · exact k1.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
          · exact k2.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ} {S S' : Type}
variable {b : ℕ} {κ κ' : JSpace}

theorem leadK_eq (X : Lie N) (b : ℕ) (κ κ' : JSpace) (Λ : TKer N κ.Ty κ'.Ty) :
    leadK X b κ κ' Λ = TKer.ofFrame X (κ.sites b) (κ'.sites b) (fun t s s' => Λ.eval t s s') := rfl

/-- **The values of a lead kernel in transport frames.** -/
theorem fc_leadK (X : Lie N) (b : ℕ) (κ κ' : JSpace) (Λ : TKer N κ.Ty κ'.Ty) (j : Fin 3) (s : κ.Ty)
    (s' : κ'.Ty) : YMFlow.Lib.Taylor.fc X (κ.sites b) (κ'.sites b) (leadK X b κ κ' Λ) j s s' = Λ j s s' := by
  simp only [YMFlow.Lib.Taylor.fc]
  rw [leadK_eq, YMFlow.Lib.Taylor.tcM_frame_ofFrame _ _ _ _ s s' (YMFlow.Lib.Taylor.smM_eval Λ s s') j, YMFlow.Lib.Taylor.tcM_eval_Scaling]

theorem commColourX_leadK {X : Lie N} (Λ : TKer N κ.Ty κ'.Ty) (hc : ∀ j s s', Commute (Λ j s s') (adMat X)) :
    (leadK X b κ κ' Λ).CommColourX X := by
  rw [leadK_eq]
  exact YMFlow.Lib.Torus.commColourX_ofFrame _ _ (fun s s' => YMFlow.Lib.Taylor.smM_eval Λ s s') fun t s s' =>
    YMFlow.Lib.Torus.commute_eval (fun n s s' => (hc n s s').symm.eq) t s s'

theorem leadK_sub (X : Lie N) (b : ℕ) (κ κ' : JSpace) (Λ₁ Λ₂ : TKer N κ.Ty κ'.Ty) :
    leadK X b κ κ' Λ₁ - leadK X b κ κ' Λ₂ = leadK X b κ κ' (Λ₁ - Λ₂) := by
  funext n s s'
  ext α β
  have h1 := (YMFlow.Lib.Taylor.smM_Upsilon X ((κ.sites b).pos s) ((κ'.sites b).pos s')).mul (YMFlow.Lib.Taylor.smM_eval Λ₁ s s')
  have h2 := (YMFlow.Lib.Taylor.smM_Upsilon X ((κ.sites b).pos s) ((κ'.sites b).pos s')).mul (YMFlow.Lib.Taylor.smM_eval Λ₂ s s')
  simp only [leadK_eq, Pi.sub_apply, Matrix.sub_apply, TKer.ofFrame]
  rw [← YMFlow.Lib.Taylor.taylorCoeff_sub (h1 α β) (h2 α β) (by omega)]
  congr 1
  funext t
  rw [YMFlow.Lib.Gaussian.eval_sub, Matrix.mul_sub, Matrix.sub_apply]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ContDiff
open YMFlow
variable {N : ℕ} {S S' : Type}

theorem one_add_rpow_le {L : ℝ} (hL : 1 ≤ L) (C : ℝ) : (1 + L) ^ C ≤ 2 ^ |C| * L ^ (max C 1) := by
  have hL0 : 0 < L := by linarith
  have hM := Real.rpow_le_rpow_of_exponent_le hL (le_max_left C 1)
  rcases le_total 0 C with hC | hC
  · calc (1 + L) ^ C ≤ (2 * L) ^ C := Real.rpow_le_rpow (by linarith) (by linarith) hC
      _ = 2 ^ C * L ^ C := Real.mul_rpow (by norm_num) hL0.le
      _ ≤ 2 ^ |C| * L ^ (max C 1) := by
        rw [abs_of_nonneg hC]
        exact mul_le_mul_of_nonneg_left hM (by positivity)
  · have h1 : (1 : ℝ) ≤ 2 ^ |C| := Real.one_le_rpow (by norm_num) (abs_nonneg C)
    have h2 := Real.rpow_le_rpow_of_nonpos hL0 (by linarith : L ≤ 1 + L) hC
    have h3 : 0 ≤ L ^ (max C 1) := by positivity
    nlinarith

end YMFlow.Lib.Resolvent
