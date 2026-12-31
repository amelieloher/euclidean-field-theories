module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Taylor.Taylor23

/-!
# YMFlow.Lib.Taylor.Taylor22

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.Curve`
- `YMFlow.M3.Proofs.Spin.KD`
- `YMFlow.M3.Proofs.Ward.Stat`
- `YMFlow.M3.Proofs.Spin.Inv`
- `YMFlow.M3.Proofs.Spin.TK`
- `YMFlow.M3.Proofs.Ward.OneP`
- `YMFlow.M3.Proofs.Ward.StatG`
- `YMFlow.M3.Proofs.Ward.TS1`
- `YMFlow.M3.Proofs.Compositions.Assemble`
- `YMFlow.M3.Proofs.Spin.Shift`
- `YMFlow.M3.Proofs.Ward.Pol3`
- `YMFlow.M3.Proofs.Ward.TS2`
- `YMFlow.M3.Proofs.Spin.Bnd`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem gaugeAct_gS_off {x : Pt ℤ} (Z : Lie N) (s : ℝ) (V : Field ℤ (SU N)) {e : Link ℤ}
    (he : e ∉ YMFlow.Lib.Misc.sL x) : gaugeAct (gS x Z s) V e = V e := by
  rw [YMFlow.Lib.Misc.mem_Sx_iff, not_or] at he
  simp [gaugeAct, gS_off Z s he.1, gS_off Z s he.2]

/-- **`𝒟(A)φ` vanishes off the links at the point of `φ`.** -/
theorem transDA_off (X : Lie N) (t : ℝ) {x : Pt ℤ} (Z : Lie N) (A : Field ℤ (Lie N)) {e : Link ℤ}
    (he : e ∉ YMFlow.Lib.Misc.sL x) : transDA X t A (Pi.single x Z) e = 0 := by
  rw [transDA_eq]
  have : (fun s => logSU (Mk X t x Z A s e)) = fun _ => logSU (Mk X t x Z A 0 e) := by
    funext s
    unfold Mk
    rw [show (fun y => expSU ((-s) • (Pi.single x Z : Pt ℤ → Lie N) y)) = gS x Z s from rfl,
      show (fun y => expSU ((-(0 : ℝ)) • (Pi.single x Z : Pt ℤ → Lie N) y)) = gS x Z 0 from rfl,
      gaugeAct_gS_off Z s _ he, gaugeAct_gS_off Z 0 _ he]
  rw [this, deriv_const, YMFlow.Lib.Misc.matAct_zero]

/-- **The gauge curve.** There is a slice neighbourhood `S` of `0` such that for `A ∈ S` the curve `A + c(s)`,
`c` supported on the links at `x`, starts at `A`, has velocity `transDA X t A φ` and transports
`transField X t A` by the gauge transformation `e^{-sφ}`. -/
theorem curve_exists (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) :
    ∃ S : Set (Field ℤ (Lie N)), SliceNhd S 0 ∧ ∀ A ∈ S, ∃ c : ℝ → (YMFlow.Lib.Misc.sL x → Lie N), c 0 = 0 ∧
      HasDerivAt c (fun k => transDA X t A (Pi.single x Z) k.1) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), transField X t (A + extK (YMFlow.Lib.Misc.sL x) (c s)) = gaugeAct (gS x Z s) (transField X t A) := by
  obtain ⟨O, hOo, h1O, hO⟩ := exists_good_nhd (N := N)
  have hsm := eventually_small_lie hOo h1O
  -- the set of good values of the transported coordinate, a neighbourhood of `0`
  set P : Set (Lie N) := {Y | logSU (expSU Y) = Y ∧ ((expSU Y : SU N) : YMFlow.Lib.SUChart.Mat N) ∈ O}
  have hP : P ∈ 𝓝 (0 : Lie N) := hsm
  let S : Set (Field ℤ (Lie N)) := {A | ∀ e ∈ YMFlow.Lib.Misc.sL x, trA X t A e ∈ P}
  refine ⟨S, ?_, ?_⟩
  · intro k F
    have : ∀ e ∈ YMFlow.Lib.Misc.sL x, ∀ᶠ y in 𝓝 (0 : Fin k → ℝ), trA X t (0 + ∑ i, y i • F i) e ∈ P := by
      intro e _
      have hc : Continuous fun y : Fin k → ℝ => trA X t (0 + ∑ i, y i • F i) e := by
        simp only [trA, zero_add, Finset.sum_apply, Pi.smul_apply, ← YMFlow.Lib.SUChart.matActL_apply]
        fun_prop
      have h0 : trA X t (0 + ∑ i, (0 : Fin k → ℝ) i • F i) e = 0 := by
        simp [trA, YMFlow.Lib.Misc.matAct_zero]
      exact hc.continuousAt.preimage_mem_nhds (by rw [h0]; exact hP)
    rw [← Filter.eventually_all_finset] at this
    exact this
  intro A hA
  let c : ℝ → (YMFlow.Lib.Misc.sL x → Lie N) := fun s k => curveV X t x Z A s k.1 - A k.1
  refine ⟨c, ?_, ?_, ?_⟩
  · funext k
    have hk := (hA k.1 k.2).1
    simp only [c, curveV, Mk_zero, hk, Pi.zero_apply]
    rw [trA, matAct_Upsilon_cancel, sub_self]
  · rw [hasDerivAt_pi]
    intro k
    have hdiff : DifferentiableAt ℝ (fun s => logSU (Mk X t x Z A s k.1)) 0 := by
      have hl : DifferentiableAt ℝ (logSeries : YMFlow.Lib.SUChart.Mat N → YMFlow.Lib.SUChart.Mat N) ((Mk X t x Z A 0 k.1 : SU N) : YMFlow.Lib.SUChart.Mat N) := by
        rw [Mk_zero]
        exact ((hO _ (hA k.1 k.2).2).1.differentiableAt (by simp))
      have hm : DifferentiableAt ℝ (fun s : ℝ => ((Mk X t x Z A s k.1 : SU N) : YMFlow.Lib.SUChart.Mat N)) 0 :=
        (contDiff_Mk_val X t x Z A k.1).differentiable (by simp) 0
      have hl2 : DifferentiableAt ℝ (fun s => logSeries ((Mk X t x Z A s k.1 : SU N) : YMFlow.Lib.SUChart.Mat N)) 0 :=
        DifferentiableAt.comp (x := (0 : ℝ)) (g := (logSeries : YMFlow.Lib.SUChart.Mat N → YMFlow.Lib.SUChart.Mat N)) hl hm
      have h3 : DifferentiableAt ℝ (fun s => YMFlow.Lib.SUChart.skewL N (logSeries ((Mk X t x Z A s k.1 : SU N) : YMFlow.Lib.SUChart.Mat N))) 0 :=
        (YMFlow.Lib.SUChart.skewL N).differentiableAt.comp 0 hl2
      exact h3
    have h := ((YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt k.1) (ptR k.1.1))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      hdiff.hasDerivAt).sub_const (A k.1)
    exact h
  · have hev : ∀ e ∈ YMFlow.Lib.Misc.sL x, ∀ᶠ s in 𝓝 (0 : ℝ), ((Mk X t x Z A s e : SU N) : YMFlow.Lib.SUChart.Mat N) ∈ O := by
      intro e he
      have hc := (contDiff_Mk_val X t x Z A e).continuous.continuousAt (x := (0 : ℝ))
      refine hc.preimage_mem_nhds (hOo.mem_nhds ?_)
      rw [Mk_zero]
      exact (hA e he).2
    rw [← Filter.eventually_all_finset] at hev
    filter_upwards [hev] with s hs
    funext e
    by_cases he : e ∈ YMFlow.Lib.Misc.sL x
    · have hx : (A + extK (YMFlow.Lib.Misc.sL x) (c s)) e = curveV X t x Z A s e := by
        simp [extK, he, c]
      rw [transField_eq, expMul, trA, hx, curveV, matAct_Upsilon_cancel']
      have hlog : expSU (logSU (Mk X t x Z A s e)) = Mk X t x Z A s e := by
        have := (hO _ (hs e he)).2 (Mk X t x Z A s e).2
        exact this
      rw [hlog]
      unfold Mk
      rw [mul_assoc, inv_mul_cancel, mul_one]
      rfl
    · have hx : (A + extK (YMFlow.Lib.Misc.sL x) (c s)) e = A e := by
        simp [extK, he]
      rw [gaugeAct_gS_off Z s _ he, transField_eq, transField_eq, expMul, expMul, trA, trA, hx]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Dm_eq_zero (X : Lie N) (t : ℝ) {e' : Link ℤ} {x : Pt ℤ} (h : e' ∉ YMFlow.Lib.Misc.sL x) : Dm X t e' x = 0 := by
  have h1 : x ≠ e'.tgt := fun h' => h (mem_Sx (Or.inr h'.symm))
  have h2 : x ≠ e'.1 := fun h' => h (mem_Sx (Or.inl h'.symm))
  simp [Dm, h1, h2]

theorem Th_eq (X : Lie N) (t : ℝ) (f : Link ℤ) : Th X t f = YMFlow.Lib.SUChart.Ex X (theta f * t) := Upsilon_x_m X t f

theorem tsum_sandwich_apply {ι : Type*} (H : ι → LieEnd N) (hs : ∀ a b, Summable fun p => H p a b)
    (M M' : LieEnd N) (α β : LieIdx N) :
    ∑' p, (M.transpose * H p * M') α β = (M.transpose * tsumM H * M') α β := by
  have := congrFun (congrFun (tsum_sandwich H hs M M') α) β
  exact this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The chart of the term at `U^{(t)}`. -/
abbrev chartT (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) :
    (shiftLinks p.1 p.2 → Lie N) → ℝ :=
  chart (fun V => W.a p.2 (translate p.1 V)) (shiftLinks p.1 p.2) (magField X t)

theorem restr_atI (X : Lie N) (t : ℝ) (Y : Finset (Link ℤ)) (e : Link ℤ) (Y' : Lie N) :
    restr X t Y (atI e Y') = fun f => if f.1 = e then matAct (Upsilon X t (ptR e.1) (midpt e)) Y' else 0 := by
  funext f
  by_cases h : f.1 = e
  · simp [restr, trA, atI, h]
  · simp [restr, trA, atI, h, YMFlow.Lib.Misc.matAct_zero]

theorem norm_restr_atI_le (X : Lie N) (t : ℝ) (Y : Finset (Link ℤ)) (e : Link ℤ) (Y' : Lie N) :
    ‖restr X t Y (atI e Y')‖ ≤ ‖matAct (Upsilon X t (ptR e.1) (midpt e)) Y'‖ := by
  rw [restr_atI]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun f => ?_
  split_ifs
  · exact le_rfl
  · simp

theorem restr_atI_eq_zero (X : Lie N) (t : ℝ) {Y : Finset (Link ℤ)} {e : Link ℤ} (Y' : Lie N) (he : e ∉ Y) :
    restr X t Y (atI e Y') = 0 := by
  rw [restr_atI]
  funext f
  have : f.1 ≠ e := fun h => he (h ▸ f.2)
  simp [this]

/-- The weight of a list of directions. -/
def wtL (X : Lie N) (t : ℝ) (l : List (Link ℤ × Lie N)) : ℝ :=
  ∏ i : Fin l.length, ‖matAct (Upsilon X t (ptR (l.get i).1.1) (midpt (l.get i).1)) (l.get i).2‖

/-- The derivatives of the entries of `𝒟(·)φ` at `0`. -/
abbrev Gd (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (γ : LieIdx N) (l : List (Link ℤ × Lie N)) : ℝ :=
  dD (fun A => inner ℝ (lieBasis N γ) (transDA X t A (Pi.single x Z) k)) 0 l

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `s ↦ h(exp(sz)V)`. -/
def Fz (h : Field ℤ (SU N) → ℝ) (V : Field ℤ (SU N)) (z : Field ℤ (Lie N)) (s : ℝ) : ℝ :=
  h (expMul (s • z) V)

/-- `σ ↦ σ z|_T`. -/
def lineL (T : Finset (Link ℤ)) (z : Field ℤ (Lie N)) : ℝ →L[ℝ] (T → Lie N) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (rT T z)

/-- The two-link field `v@e + w@e'`. -/
def z2 (e e' : Link ℤ) (v w : Lie N) : Field ℤ (Lie N) := atLink e v + atLink e' w

theorem norm_rT_z2_le (T : Finset (Link ℤ)) (e e' : Link ℤ) (v w : Lie N) :
    ‖rT T (z2 e e' v w)‖ ≤ ‖v‖ + ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun f => ?_
  simp only [rT, LinearMap.coe_mk, AddHom.coe_mk, z2, Pi.add_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · by_cases h : (f : Link ℤ) = e
    · rw [h]; simp [atLink]
    · simp [atLink, h]
  · by_cases h : (f : Link ℤ) = e'
    · rw [h]; simp [atLink]
    · simp [atLink, h]

/-- The bound of the terms. -/
def ubd (W : LocalTerms N c Cj) (e e' : Link ℤ) (v w : Lie N) (p : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  if e ∈ YMFlow.Lib.Misc.supp p ∨ e' ∈ YMFlow.Lib.Misc.supp p then 2 * (cNorm (W.a p.2) p.2 2).toReal * (1 + (‖v‖ + ‖w‖)) ^ 2 else 0

theorem finDiff_z2 (V : Field ℤ (SU N)) (s : ℝ) (e e' : Link ℤ) (v w : Lie N) :
    FinDiff V (expMul (s • z2 e e' v w) V) := by
  refine (Set.toFinite ({e, e'} : Set (Link ℤ))).subset fun f hf => ?_
  simp only [Set.mem_setOf_eq] at hf
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  apply hf
  simp [expMul, z2, atLink, h.1, h.2, YMFlow.Lib.SUChart.expSU_zero']

/-- `Q(z) = Σ_p D²h_p[z,z]` for `z = x@e + y@e'` at `U^{(t)}`. -/
def Qf (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e e' : Link ℤ) (x y : Lie N) : ℝ :=
  ∑' p, hess2 (YMFlow.Lib.Series.fT W p) (magField X t) (z2 e e' x y) (z2 e e' x y)

theorem iteratedDeriv_two_neg (g : ℝ → ℝ) : iteratedDeriv 2 (fun s => g (-s)) 0 = iteratedDeriv 2 g 0 := by
  rw [iteratedDeriv_comp_neg]
  simp

theorem hess2_add_left {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn h (T : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) (V : Field ℤ (SU N)) (a b d : Field ℤ (Lie N)) :
    hess2 h V (a + b) d = hess2 h V a d + hess2 h V b d := by
  rw [hess2_eq hdep hsm, hess2_eq hdep hsm, hess2_eq hdep hsm, map_add, map_add]
  rfl

theorem hess2_add_right {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn h (T : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) (V : Field ℤ (SU N)) (a b d : Field ℤ (Lie N)) :
    hess2 h V d (a + b) = hess2 h V d a + hess2 h V d b := by
  rw [hess2_eq hdep hsm, hess2_eq hdep hsm, hess2_eq hdep hsm, map_add, map_add]

theorem hess2_comm {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn h (T : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) (V : Field ℤ (SU N)) (a b : Field ℤ (Lie N)) :
    hess2 h V a b = hess2 h V b a := by
  rw [hess2_eq hdep hsm, hess2_eq hdep hsm]
  exact ((hsm V).of_le (YMFlow.Lib.Taylor.le_smooth 2)).isSymmSndFDerivAt (by simp) _ _

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.SmoothM

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem sub' {F G : ℝ → LieEnd N} (hF : SmoothM F) (hG : SmoothM G) : SmoothM fun t => F t - G t :=
  fun α β => by simpa using (hF α β).sub (hG α β)

theorem ite' (p : Prop) [Decidable p] {F : ℝ → LieEnd N} (hF : SmoothM F) :
    SmoothM fun t => if p then F t else 0 := by
  by_cases h : p
  · simpa [h] using hF
  · simpa [h] using SmoothM.const (0 : LieEnd N)

end YMFlow.Lib.Taylor.SmoothM

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `𝒦(t)(e,e') = Θ_eᵀ H(t) Θ_{e'}`. -/
def Kt (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e e' : Link ℤ) : LieEnd N :=
  (Th X t e).transpose * HH W X e e' t * Th X t e'

theorem smoothM_Th (X : Lie N) (f : Link ℤ) : SmoothM fun t => Th X t f := by
  simp only [Th_eq]
  exact smoothM_Ex X (theta f)

theorem smoothM_Dm (X : Lie N) (e : Link ℤ) (x : Pt ℤ) : SmoothM fun t => Dm X t e x := by
  have h2 : SmoothM fun t => YMFlow.Lib.SUChart.Ex X (-(theta e * t)) := by
    have := smoothM_Ex X (-theta e)
    simpa only [neg_mul] using this
  exact SmoothM.sub' (SmoothM.ite' _ (smoothM_Ex X _)) (SmoothM.ite' _ h2)

theorem Dm_eq_zero' (X : Lie N) (t : ℝ) {e : Link ℤ} {x : Pt ℤ} (h : x ∉ ({e.1, e.tgt} : Finset (Pt ℤ))) :
    Dm X t e x = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  simp [Dm, h.1, h.2]

theorem sum_fin3_conv {M : Type*} [AddCommMonoid M] (n : Fin 3) (f : ℕ → ℕ → M) :
    ∑ a : Fin 3, ∑ b : Fin 3, (if (a : ℕ) + b = n then f a b else 0) =
      ∑ a ∈ Finset.range ((n : ℕ) + 1), f a (n - a) := by
  fin_cases n <;> simp [Fin.sum_univ_three, Finset.sum_range_succ]

theorem tcM_zero_fun (n : ℕ) : tcM n (fun _ : ℝ => (0 : LieEnd N)) = 0 := by
  rw [tcM_const]; split_ifs <;> rfl

/-- A product of kernels given by functions of `t`, with finitely many nonzero terms. -/
theorem mul_eq_tcM {S S' S'' : Type} (F : TKer N S S') (G : TKer N S' S'') (s : S) (s'' : S'')
    (Ft Gt : ℝ → S' → LieEnd N) (T : Finset S')
    (hF : ∀ (n : Fin 3) s', F n s s' = tcM n (fun t => Ft t s'))
    (hG : ∀ (n : Fin 3) s', G n s' s'' = tcM n (fun t => Gt t s'))
    (hFs : ∀ s', SmoothM fun t => Ft t s') (hGs : ∀ s', SmoothM fun t => Gt t s')
    (hT : ∀ s' ∉ T, (∀ t, Ft t s' = 0) ∨ ∀ t, Gt t s' = 0) (n : Fin 3) :
    F.mul G n s s'' = tcM n (fun t => ∑ s' ∈ T, Ft t s' * Gt t s') := by
  have hz : ∀ (a b : Fin 3), ∀ s' ∉ T, F a s s' * G b s' s'' = 0 := by
    intro a b s' hs
    rcases hT s' hs with h | h
    · rw [hF, show (fun t => Ft t s') = fun _ => 0 from funext h, tcM_zero_fun, Matrix.zero_mul]
    · rw [hG, show (fun t => Gt t s') = fun _ => 0 from funext h, tcM_zero_fun, Matrix.mul_zero]
  have h1 : ∀ a b : Fin 3, ∑' s', F a s s' * G b s' s'' = ∑ s' ∈ T, F a s s' * G b s' s'' :=
    fun a b => tsum_eq_sum (fun s' hs => hz a b s' hs)
  have hn : (n : ℕ) ≤ 2 := by omega
  unfold TKer.mul
  simp only [h1]
  simp only [hF, hG]
  rw [tcM_sum _ (fun s' _ => (hFs s').mul (hGs s')) hn]
  simp only [Finset.ite_sum_zero]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [tcM_mul (hFs s') (hGs s') hn]
  exact sum_fin3_conv n (fun a b => tcM a (fun t => Ft t s') * tcM b (fun t => Gt t s'))

theorem Dker0_mulSummable_left {S : Type} (F : TKer N S (Link ℤ)) (X : Lie N) :
    F.MulSummable (Dker0 X) := by
  intro a b s x α β
  refine summable_of_ne_finset_zero (s := YMFlow.Lib.Misc.sL x) fun e' he' => ?_
  rw [Dker0_eq, show (fun t => Dm X t e' x) = fun _ => 0 from funext fun t => Dm_eq_zero X t he',
    tcM_zero_fun, Matrix.mul_zero, Matrix.zero_apply]

theorem Dker0_mulSummable_adj (X : Lie N) : (Dker0 X).MulSummable (Dker0 X).adj := by
  intro a b e e'' α β
  refine summable_of_ne_finset_zero (s := ({e.1, e.tgt} : Finset (Pt ℤ))) fun x hx => ?_
  rw [Dker0_eq, show (fun t => Dm X t e x) = fun _ => 0 from funext fun t => Dm_eq_zero' X t hx,
    tcM_zero_fun, Matrix.zero_mul, Matrix.zero_apply]

/-- `(𝒟(t)𝒟(t)*)(e,e')`. -/
def DDt (X : Lie N) (t : ℝ) (e e' : Link ℤ) : LieEnd N :=
  ∑ x ∈ ({e.1, e.tgt} : Finset (Pt ℤ)), Dm X t e x * (Dm X t e' x).transpose

/-- `𝒫(t) = 𝒦(t) + 𝒟(t)𝒟(t)*`. -/
def Ptt (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e e' : Link ℤ) : LieEnd N :=
  Kt W X t e e' + DDt X t e e'

theorem smoothM_DDt (X : Lie N) (e e' : Link ℤ) : SmoothM fun t => DDt X t e e' :=
  SmoothM.sum _ fun x _ => (smoothM_Dm X e x).mul (smoothM_Dm X e' x).transpose

theorem DD_mul (X : Lie N) (e e' : Link ℤ) (n : Fin 3) :
    (Dker0 X).mul (Dker0 X).adj n e e' = tcM n (fun t => DDt X t e e') :=
  mul_eq_tcM _ _ e e' (fun t x => Dm X t e x) (fun t x => (Dm X t e' x).transpose) {e.1, e.tgt}
    (fun n x => Dker0_eq X n e x)
    (fun n x => by
      show (Dker0 X n e' x).transpose = _
      rw [Dker0_eq, tcM_transpose])
    (fun x => smoothM_Dm X e x) (fun x => (smoothM_Dm X e' x).transpose)
    (fun x hx => Or.inl fun t => Dm_eq_zero' X t hx) n

theorem tcM_eval {S S' : Type} (F : TKer N S S') (s : S) (s' : S') (b : Fin 3) :
    tcM b (fun t => F.eval t s s') = F b s s' := by
  ext α β
  simp only [tcM, TKer.eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [(YMFlow.Lib.Taylor.taylorCoeff_sum_Output _ _ _ (fun (n : Fin 3) _ => (by fun_prop : ContDiffAt ℝ b (fun t : ℝ => t ^ (n : ℕ) * F n s s' α β) 0)))]
  simp only [YMFlow.Lib.Taylor.taylorCoeff_pow_mul, Fin.val_inj]
  simp

/-- **The coefficients in transport frames**: `[t^j](Υ(m',m)𝒫(e,e'))`. -/
theorem tc_frame (X : Lie N) (F : TKer N (Link ℤ) (Link ℤ)) (G : ℝ → LieEnd N) (e e' : Link ℤ)
    (hF : ∀ n : Fin 3, F n e e' = tcM n G) (hG : SmoothM G) {j : ℕ} (hj : j ≤ 2) (α β : LieIdx N) :
    taylorCoeff j (fun t => F.frame X linkSites linkSites t e e' α β) =
      tcM j (fun t => Upsilon X t (midpt e') (midpt e) * G t) α β := by
  have hU : SmoothM fun t => Upsilon X t (midpt e') (midpt e) := by
    simp only [YMFlow.Lib.SUChart.Upsilon_eq_Ex]
    exact smoothM_Ex X _
  have hE : SmoothM fun t => F.eval t e e' :=
    SmoothM.sum _ fun n _ => SmoothM.smul (contDiff_id.pow (n : ℕ)) (SmoothM.const _)
  suffices h : tcM j (fun t => Upsilon X t (midpt e') (midpt e) * F.eval t e e') =
      tcM j (fun t => Upsilon X t (midpt e') (midpt e) * G t) from congrFun (congrFun h α) β
  rw [tcM_mul hU hE hj, tcM_mul hU hG hj]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have h := tcM_eval F e e' ⟨j - a, by omega⟩
  rw [hF] at h
  rw [show tcM (j - a) (fun t => F.eval t e e') = tcM (j - a) G from h]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem trA_smul (X : Lie N) (t s : ℝ) (A : Field ℤ (Lie N)) : trA X t (s • A) = s • trA X t A := by
  funext e; simp only [trA, Pi.smul_apply, YMFlow.Lib.SUChart.matAct_smul]

theorem diff_transField_smul (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (A : Field ℤ (Lie N)) (s : ℝ) :
    W.diff (magField X t) (transField X t (s • A)) = ∑' p, YMFlow.Lib.Series.phi W (magField X t) (trA X t A) p s := by
  rw [transField_eq, trA_smul]
  rfl

/-- The uniform bound of the terms. -/
def vB (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) (M : ℝ) (p : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  ∑ e ∈ S, if e ∈ shiftLinks p.1 p.2 then 2 * (cNorm (W.a p.2) p.2 3).toReal * (1 + M) ^ 3 else 0

theorem le_vB (W : LocalTerms N c Cj) {S : Finset (Link ℤ)} {M : ℝ} (hM : 0 ≤ M) (p : Pt ℤ × Finset (Link ℤ))
    {e : Link ℤ} (he : e ∈ S) (hp : e ∈ shiftLinks p.1 p.2) :
    2 * (cNorm (W.a p.2) p.2 3).toReal * (1 + M) ^ 3 ≤ vB W S M p := by
  unfold vB
  have h0 : ∀ f ∈ S, 0 ≤ (if f ∈ shiftLinks p.1 p.2 then
      2 * (cNorm (W.a p.2) p.2 3).toReal * (1 + M) ^ 3 else 0) := by
    intro f _
    split_ifs
    · have := ENNReal.toReal_nonneg (a := cNorm (W.a p.2) p.2 3); positivity
    · exact le_rfl
  have := Finset.single_le_sum h0 he
  rwa [if_pos hp] at this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The field label as a direction. -/
abbrev dirOf (i : FLab N) : Link ℤ × Lie N := (i.1, lieBasis N i.2)

/-- The `t`-function of `Φ'''`. -/
def phi3F (W : LocalTerms N c Cj) (X : Lie N) (i j k : FLab N) (t : ℝ) : ℝ :=
  ∑' p, dD (tTerm W X t p) 0 [dirOf i, dirOf j, dirOf k]

/-- The `t`-function of `𝒦`. -/
def kF (W : LocalTerms N c Cj) (X : Lie N) (i j : FLab N) (t : ℝ) : ℝ :=
  ∑' p, dD (tTerm W X t p) 0 [dirOf i, dirOf j]

/-- The `t`-function of the entry of `𝒟_{is}`. -/
def dF (X : Lie N) (l : List (Link ℤ × Lie N)) (k : FLab N) (φ : GLab N) (t : ℝ) : ℝ :=
  Gd X t φ.1 (lieBasis N φ.2) k.1 k.2 l

theorem dirDeriv_two_Ward (F : Field ℤ (Lie N) → ℝ) (e e' : Link ℤ) (Y Y' : Lie N) :
    dirDeriv F 0 ![e, e'] ![Y, Y'] = dD F 0 [(e, Y), (e', Y')] := by
  rw [← dD_ofFn_dirDeriv]
  rfl

theorem phiVert_eq (W : LocalTerms N c Cj) (X : Lie N) (i j k : FLab N) (n : Fin 3) :
    phiVert W X ![i, j, k] n = taylorCoeff n (phi3F W X i j k) := by
  unfold phiVert transDerivW phi3F
  congr 1

theorem Kker_eq_Ward (W : LocalTerms N c Cj) (X : Lie N) (i j : FLab N) (n : Fin 3) :
    (Kker W X).entFF i j n = taylorCoeff n (kF W X i j) := by
  unfold TKer.entFF Kker transK kF
  congr 1

theorem Dker_eq {l : ℕ} (X : Lie N) (is : Fin l → FLab N) (k : FLab N) (φ : GLab N) (n : Fin 3) :
    (Dker X is).entFG k φ n = taylorCoeff n (dF X (List.ofFn fun m => dirOf (is m)) k φ) := by
  unfold TKer.entFG Dker dF Gd
  congr 1
  funext t
  rw [← dD_ofFn_dirDeriv]

/-- **The entries of `𝒟_{is}` vanish off the links at the point of `φ`.** -/
theorem dF_off (X : Lie N) (l : List (Link ℤ × Lie N)) {k : FLab N} {φ : GLab N} (hk : k.1 ∉ YMFlow.Lib.Misc.sL φ.1)
    (t : ℝ) : dF X l k φ t = 0 := by
  unfold dF Gd
  have : (fun A => inner ℝ (lieBasis N k.2) (transDA X t A (Pi.single φ.1 (lieBasis N φ.2)) k.1)) = fun _ => 0 := by
    funext A
    rw [transDA_off X t _ A hk, inner_zero_right]
  rw [this, dD_eq]
  have h0 : sliceX (fun _ : Field ℤ (Lie N) => (0 : ℝ)) 0 (fieldsL l) = fun _ => 0 := rfl
  rw [h0]
  simp

/-- A sum over the field labels of a function vanishing off the links at `x` is finite. -/
theorem tsum_FLab_eq (x : Pt ℤ) (f : FLab N → ℝ) (hf : ∀ k : FLab N, k.1 ∉ YMFlow.Lib.Misc.sL x → f k = 0) :
    ∑' k : FLab N, f k = ∑ e ∈ YMFlow.Lib.Misc.sL x, ∑ γ : LieIdx N, f (e, γ) := by
  rw [tsum_eq_sum (s := YMFlow.Lib.Misc.sL x ×ˢ Finset.univ), Finset.sum_product]
  intro k hk
  refine hf k fun h => hk ?_
  simp [h]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `L(P,Q) = log(exp P exp Q)`. -/
def Lg (q : Lie N × Lie N) : Lie N := YMFlow.Lib.SUChart.lg N (NormedSpace.exp q.1.mat * NormedSpace.exp q.2.mat)

theorem expProd_zero : (fun q : Lie N × Lie N => NormedSpace.exp q.1.mat * NormedSpace.exp q.2.mat) 0 = 1 := by
  simp [YMFlow.Lib.SUChart.mat_zero]

theorem contDiffAt_Lg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Lg (N := N)) 0 := by
  have hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.SUChart.lg N)
      ((fun q : Lie N × Lie N => NormedSpace.exp q.1.mat * NormedSpace.exp q.2.mat) 0) := by
    rw [expProd_zero]; exact YMFlow.Lib.SUChart.contDiffAt_lg
  exact hg.comp (0 : Lie N × Lie N) YMFlow.Lib.SUChart.contDiff_expProd.contDiffAt

theorem Lg_zero_Ward : Lg (0 : Lie N × Lie N) = 0 := by
  simp [Lg, YMFlow.Lib.SUChart.mat_zero, YMFlow.Lib.SUChart.lg_one]

theorem Lg_zero' : Lg ((0 : Lie N), (0 : Lie N)) = 0 := YMFlow.Lib.Taylor.Lg_zero_Ward

theorem eventually_expSU_Lg : ∀ᶠ q in 𝓝 (0 : Lie N × Lie N), expSU (Lg q) = expSU q.1 * expSU q.2 := by
  rcases mem_nhds_iff.1 (YMFlow.Lib.SUChart.eventually_expSU_lg (N := N)) with ⟨O, hO, hOo, h1⟩
  have hc := (YMFlow.Lib.SUChart.contDiff_expProd (N := N)).continuous
  have e0 : NormedSpace.exp ((0 : Lie N × Lie N).1.mat) * NormedSpace.exp ((0 : Lie N × Lie N).2.mat) = 1 :=
    expProd_zero
  have hpre := hc.continuousAt (x := 0).preimage_mem_nhds (by rw [e0]; exact hOo.mem_nhds h1)
  filter_upwards [hpre] with q hq
  rw [Lg, hO hq (expSU q.1 * expSU q.2).2]
  rfl

theorem magField_add (X : Lie N) (t τ : ℝ) (f : Link ℤ) :
    magField X (t + τ) f = expSU ((τ * YMFlow.Lib.Laplace.th1 f) • X) * magField X t f := by
  unfold magField YMFlow.Lib.Laplace.th1
  split_ifs
  · rw [YMFlow.Lib.SUChart.expSU_mul_smul]; congr 2; ring
  · rw [mul_zero, YMFlow.Lib.SUChart.expSU_smul_zero, one_mul]

/-- The inner map `(τ,a) ↦ (L(a_f, τκ_fX))_f`. -/
def LamT (X : Lie N) (Y : Finset (Link ℤ)) (q : ℝ × (Y → Lie N)) : Y → Lie N :=
  fun f => Lg (q.2 f, (q.1 * YMFlow.Lib.Laplace.th1 f.1) • X)

/-- The chart at `U^{(t)}` composed with the inner map. -/
def HT (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ))
    (q : ℝ × (shiftLinks p.1 p.2 → Lie N)) : ℝ :=
  chartT W X t p (LamT X (shiftLinks p.1 p.2) q)

theorem LamT_zero (X : Lie N) (Y : Finset (Link ℤ)) : LamT X Y 0 = 0 := by
  funext f
  simp [LamT, Lg_zero']

theorem contDiffAt_LamT (X : Lie N) (Y : Finset (Link ℤ)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (LamT X Y) 0 := by
  refine contDiffAt_pi.2 fun f => ?_
  have hi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × (Y → Lie N) => (q.2 f, (q.1 * YMFlow.Lib.Laplace.th1 f.1) • X) := by
    fun_prop
  have h0 : (fun q : ℝ × (Y → Lie N) => (q.2 f, (q.1 * YMFlow.Lib.Laplace.th1 f.1) • X)) 0 = 0 := by
    ext <;> simp
  have hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Lg (N := N))
      ((fun q : ℝ × (Y → Lie N) => (q.2 f, (q.1 * YMFlow.Lib.Laplace.th1 f.1) • X)) 0) := by
    rw [h0]; exact contDiffAt_Lg
  exact hg.comp (0 : ℝ × (Y → Lie N)) hi.contDiffAt

/-- The linear part of one component of the inner map. -/
def iotaL (X : Lie N) (Y : Finset (Link ℤ)) (f : Y) : ℝ × (Y → Lie N) →L[ℝ] Lie N × Lie N :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Lie N) f).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
    ((ContinuousLinearMap.fst ℝ ℝ (Y → Lie N)).smulRight (YMFlow.Lib.Laplace.th1 f.1 • X))

theorem iotaL_apply (X : Lie N) (Y : Finset (Link ℤ)) (f : Y) (q : ℝ × (Y → Lie N)) :
    iotaL X Y f q = (q.2 f, (q.1 * YMFlow.Lib.Laplace.th1 f.1) • X) := by
  show (q.2 f, q.1 • (YMFlow.Lib.Laplace.th1 f.1 • X)) = _
  rw [smul_smul]

theorem norm_iotaL_le (X : Lie N) (Y : Finset (Link ℤ)) (f : Y) :
    ‖iotaL X Y f‖ ≤ 1 + |YMFlow.Lib.Laplace.th1 f.1| * ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  rw [iotaL_apply, norm_prod_le_iff]
  have h1 : ‖q.2 f‖ ≤ ‖q‖ := (norm_le_pi_norm q.2 f).trans (norm_snd_le q)
  have h2 : |q.1| ≤ ‖q‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le q
  have hq : 0 ≤ ‖q‖ := norm_nonneg _
  constructor
  · nlinarith [abs_nonneg (YMFlow.Lib.Laplace.th1 f.1), norm_nonneg X, mul_nonneg (abs_nonneg (YMFlow.Lib.Laplace.th1 f.1)) (norm_nonneg X)]
  · rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have : |q.1| * |YMFlow.Lib.Laplace.th1 f.1| * ‖X‖ ≤ ‖q‖ * (|YMFlow.Lib.Laplace.th1 f.1| * ‖X‖) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) (norm_nonneg _)
    nlinarith [mul_nonneg (abs_nonneg (YMFlow.Lib.Laplace.th1 f.1)) (norm_nonneg X)]

/-- `1 + Σ_{i ≤ n} ‖D^iL(0)‖`. -/
def MLg (N n : ℕ) : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i (Lg (N := N)) 0‖

theorem one_le_MLg (N n : ℕ) : 1 ≤ MLg N n := by
  unfold MLg
  have : 0 ≤ ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i (Lg (N := N)) 0‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

theorem norm_iteratedFDeriv_Lg_le {n i : ℕ} (hi : i ≤ n) :
    ‖iteratedFDeriv ℝ i (Lg (N := N)) 0‖ ≤ MLg N n := by
  unfold MLg
  have := Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i (Lg (N := N)) 0‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  linarith

theorem norm_iteratedFDeriv_LamT_le (X : Lie N) (Y : Finset (Link ℤ)) {K : ℝ} (hK : 0 ≤ K)
    (hκ : ∀ f : Y, |YMFlow.Lib.Laplace.th1 f.1| ≤ K) {n i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ n) :
    ‖iteratedFDeriv ℝ i (LamT X Y) 0‖ ≤ (MLg N n * (1 + K * ‖X‖)) ^ i := by
  have hB : 0 ≤ MLg N n * (1 + K * ‖X‖) ^ i :=
    mul_nonneg (by linarith [one_le_MLg N n]) (by positivity)
  refine (YMFlow.Lib.Taylor.norm_iteratedFDeriv_pi_le_Ward (n := i) ((contDiffAt_LamT X Y).of_le (by exact_mod_cast le_top)) le_rfl hB
    fun f => ?_).trans ?_
  · have hfun : (fun q : ℝ × (Y → Lie N) => LamT X Y q f) = fun q => Lg (0 + iotaL X Y f q) := by
      funext q; rw [zero_add, iotaL_apply]; rfl
    have h0 : (0 : Lie N × Lie N) + iotaL X Y f 0 = 0 := by simp
    have hc : ContDiffAt ℝ i (Lg (N := N)) (0 + iotaL X Y f 0) := by
      rw [h0]; exact contDiffAt_Lg.of_le (by exact_mod_cast le_top)
    rw [hfun]
    refine (norm_iteratedFDeriv_comp_affine_le (iotaL X Y f) hc).trans ?_
    rw [h0]
    refine mul_le_mul (norm_iteratedFDeriv_Lg_le hi) ?_ (by positivity) (by linarith [one_le_MLg N n])
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_iotaL_le X Y f).trans ?_) i
    have := hκ f
    nlinarith [norm_nonneg X]
  · rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc MLg N n = MLg N n ^ 1 := (pow_one _).symm
      _ ≤ MLg N n ^ i := pow_le_pow_right₀ (one_le_MLg N n) hi1

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ContDiff
open YMFlow
variable {N : ℕ}

theorem one_le_one_add_log {R : ℝ} (hR : 2 ≤ R) : 1 ≤ 1 + Real.log R := by
  have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ R); linarith

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `s(f,x) = [x = y_f] - [x = x_f]`. -/
def sg (f : Link ℤ) (x : Pt ℤ) : ℝ := (if x = f.tgt then 1 else 0) - (if x = f.1 then 1 else 0)

/-- `ρ = ½(m'₀+m₀)(m₁-m'₁)`. -/
def rho (e e' : Link ℤ) : ℝ := (1 / 2) * (midpt e' 0 + midpt e 0) * (midpt e 1 - midpt e' 1)

/-- The exponent of a `𝒟𝒟*` term. -/
def bx (e e' : Link ℤ) (x : Pt ℤ) : ℝ :=
  rho e e' + ((x 1 : ℝ) - midpt e 1) * midpt e 0 - ((x 1 : ℝ) - midpt e' 1) * midpt e' 0

theorem theta_src (f : Link ℤ) : -theta f = ((f.1 1 : ℝ) - midpt f 1) * midpt f 0 := by
  unfold theta YMFlow.Lib.Laplace.th1
  rw [midpt_zero, midpt_one]
  by_cases h1 : f.2 = 1
  · simp [h1]; ring
  · simp [h1]

/-- `Φ(t)(e,e') = Υ(m',m)𝒫(t)(e,e')`. -/
def Phi (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e e' : Link ℤ) : LieEnd N :=
  Upsilon X t (midpt e') (midpt e) * Ptt W X t e e'

theorem Ex_smul_mul_smul_transpose (X : Lie N) (a b : ℝ) (r r' r'' : ℝ) :
    YMFlow.Lib.SUChart.Ex X r * ((a • YMFlow.Lib.SUChart.Ex X r') * (b • YMFlow.Lib.SUChart.Ex X r'').transpose) = (a * b) • YMFlow.Lib.SUChart.Ex X (r + r' + -r'') := by
  rw [Matrix.transpose_smul, YMFlow.Lib.SUChart.Ex_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_smul, ← YMFlow.Lib.SUChart.Ex_add, ← YMFlow.Lib.SUChart.Ex_add, smul_smul, add_assoc]

theorem midpt_shL (u : Pt ℤ) (f : Link ℤ) (a : Dir) : midpt (YMFlow.Lib.Misc.tl u f) a = midpt f a + (u a : ℝ) := by
  simp only [midpt, ptR, YMFlow.Lib.Misc.tl, Pi.add_apply, Int.cast_add]
  ring

theorem theta_shL (u : Pt ℤ) (f : Link ℤ) :
    theta (YMFlow.Lib.Misc.tl u f) = theta f + (if f.2 = 1 then (u 0 : ℝ) / 2 else 0) := by
  unfold theta YMFlow.Lib.Laplace.th1
  simp only [YMFlow.Lib.Misc.tl, Pi.add_apply, Int.cast_add]
  split_ifs <;> ring

theorem tgt_shL (u : Pt ℤ) (f : Link ℤ) : (YMFlow.Lib.Misc.tl u f).tgt = f.tgt + u := by
  simp only [Link.tgt, YMFlow.Lib.Misc.tl]
  abel

theorem sg_shL (u : Pt ℤ) (f : Link ℤ) (x : Pt ℤ) : sg (YMFlow.Lib.Misc.tl u f) (x + u) = sg f x := by
  unfold sg
  rw [tgt_shL]
  simp only [YMFlow.Lib.Misc.tl, add_left_inj]

theorem bx_shL (u : Pt ℤ) (e e' : Link ℤ) (x : Pt ℤ) : bx (YMFlow.Lib.Misc.tl u e) (YMFlow.Lib.Misc.tl u e') (x + u) = bx e e' x := by
  unfold bx rho
  simp only [midpt_shL, Pi.add_apply, Int.cast_add]
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem iteratedFDeriv_swap12 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ}
    {x : E} (hφ : ContDiffAt ℝ 3 φ x) (v : Fin 3 → E) :
    iteratedFDeriv ℝ 3 φ x (v ∘ Equiv.swap 1 2) = iteratedFDeriv ℝ 3 φ x v := by
  have d1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 φ) x :=
    (hφ.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiableAt one_ne_zero
  rw [d1.iteratedFDeriv_succ_apply_left', d1.iteratedFDeriv_succ_apply_left']
  have ht : Fin.tail (v ∘ Equiv.swap 1 2) = Fin.tail v ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> rfl
  have hev : (fun y => iteratedFDeriv ℝ 2 φ y (Fin.tail (v ∘ Equiv.swap 1 2))) =ᶠ[nhds x]
      fun y => iteratedFDeriv ℝ 2 φ y (Fin.tail v) := by
    have : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 φ y := (hφ.of_le (by norm_num)).eventually (by simp)
    filter_upwards [this] with y hy
    rw [ht]
    exact iteratedFDeriv_swap01 (k := 0) hy (Fin.tail v)
  rw [hev.fderiv_eq]
  rfl

/-- **Polarization** of a symmetric trilinear form. -/
theorem polar3 {E : Type} [AddCommGroup E] [Module ℝ E] (g : E → E → E → ℝ)
    (a1 : ∀ x x' y z, g (x + x') y z = g x y z + g x' y z) (a2 : ∀ x y y' z, g x (y + y') z = g x y z + g x y' z)
    (a3 : ∀ x y z z', g x y (z + z') = g x y z + g x y z')
    (n1 : ∀ x y z, g (-x) y z = -g x y z) (n2 : ∀ x y z, g x (-y) z = -g x y z)
    (n3 : ∀ x y z, g x y (-z) = -g x y z)
    (s01 : ∀ x y z, g y x z = g x y z) (s12 : ∀ x y z, g x z y = g x y z) (a b c : E) :
    24 * g a b c = g (a + b + c) (a + b + c) (a + b + c) - g (a + b - c) (a + b - c) (a + b - c) -
      g (a - b + c) (a - b + c) (a - b + c) + g (a - b - c) (a - b - c) (a - b - c) := by
  simp only [sub_eq_add_neg, a1, a2, a3, n1, n2, n3]
  have e1 := s01 a b c
  have e2 := s12 a b c
  have e3 := s01 a c b
  have e4 := s12 b a c
  have e5 := s01 b c a
  have e6 := s12 c a b
  have e7 := s01 c b a
  linarith

/-- `D³(chart_p)(0)[x,y,z]` for fields `x, y, z` in transport coordinates. -/
def D3 (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) (x y z : Field ℤ (Lie N)) : ℝ :=
  iteratedFDeriv ℝ 3 (chartT W X t p) 0
    ![restr X t (shiftLinks p.1 p.2) x, restr X t (shiftLinks p.1 p.2) y, restr X t (shiftLinks p.1 p.2) z]

theorem D3_diag (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) (v : Field ℤ (Lie N)) :
    D3 W X t p v v v = iteratedFDeriv ℝ 3 (chartT W X t p) 0 (fun _ => restr X t (shiftLinks p.1 p.2) v) := by
  unfold D3
  congr 1
  funext i
  fin_cases i <;> rfl

theorem upd0 {E : Type} (x y z w : E) : Function.update ![x, y, z] 0 w = ![w, y, z] := by
  funext i; fin_cases i <;> simp [Function.update]

theorem upd1 {E : Type} (x y z w : E) : Function.update ![x, y, z] 1 w = ![x, w, z] := by
  funext i; fin_cases i <;> simp [Function.update]

theorem upd2 {E : Type} (x y z w : E) : Function.update ![x, y, z] 2 w = ![x, y, w] := by
  funext i; fin_cases i <;> simp [Function.update]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)

theorem cml_add0 (x x' y z : E) : F ![x + x', y, z] = F ![x, y, z] + F ![x', y, z] := by
  have h := F.map_update_add ![x, y, z] 0 x x'
  rwa [upd0, upd0, upd0] at h

theorem cml_add1 (x y y' z : E) : F ![x, y + y', z] = F ![x, y, z] + F ![x, y', z] := by
  have h := F.map_update_add ![x, y, z] 1 y y'
  rwa [upd1, upd1, upd1] at h

theorem cml_add2 (x y z z' : E) : F ![x, y, z + z'] = F ![x, y, z] + F ![x, y, z'] := by
  have h := F.map_update_add ![x, y, z] 2 z z'
  rwa [upd2, upd2, upd2] at h

theorem cml_neg0 (x y z : E) : F ![-x, y, z] = -F ![x, y, z] := by
  have h := F.map_update_smul ![x, y, z] 0 (-1 : ℝ) x
  rw [upd0, upd0] at h
  simpa using h

theorem cml_neg1 (x y z : E) : F ![x, -y, z] = -F ![x, y, z] := by
  have h := F.map_update_smul ![x, y, z] 1 (-1 : ℝ) y
  rw [upd1, upd1] at h
  simpa using h

theorem cml_neg2 (x y z : E) : F ![x, y, -z] = -F ![x, y, z] := by
  have h := F.map_update_smul ![x, y, z] 2 (-1 : ℝ) z
  rw [upd2, upd2] at h
  simpa using h

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem restr_neg (X : Lie N) (t : ℝ) (Y : Finset (Link ℤ)) (A : Field ℤ (Lie N)) :
    restr X t Y (-A) = -restr X t Y A := by
  funext e
  simp [restr, trA, YMFlow.Lib.SUChart.matAct_neg]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `t ↦ D^m chart_{U^{(t)}}(0) w`. -/
def hT (W : LocalTerms N c Cj) (X : Lie N) (p : Pt ℤ × Finset (Link ℤ)) {m : ℕ}
    (w : Fin m → (shiftLinks p.1 p.2 → Lie N)) (t : ℝ) : ℝ :=
  iteratedFDeriv ℝ m (chartT W X t p) 0 w

/-- The embedding of `τ`. -/
abbrev inlT (Y : Finset (Link ℤ)) : ℝ →L[ℝ] ℝ × (Y → Lie N) := ContinuousLinearMap.inl ℝ ℝ (Y → Lie N)

/-- `τ ↦ D^mH(τ,0)[(0,w_i)]`. -/
def PsiT (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) {m : ℕ}
    (w : Fin m → (shiftLinks p.1 p.2 → Lie N)) (τ : ℝ) : ℝ :=
  iteratedFDeriv ℝ m (HT W X t p) (0 + inlT (shiftLinks p.1 p.2) τ) (fun i => (0, w i))

theorem PsiT_eq (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ)) {m : ℕ}
    (w : Fin m → (shiftLinks p.1 p.2 → Lie N)) :
    PsiT W X t p w = evalL (F := ℝ) (fun i => ((0 : ℝ), w i)) ∘ fun τ => iteratedFDeriv ℝ m (HT W X t p) (0 + inlT (shiftLinks p.1 p.2) τ) := rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `mx M = Σ_{αβ}|M_{αβ}|`. -/
def mx (M : LieEnd N) : ℝ := ∑ α, ∑ β, |M α β|

theorem mx_nonneg (M : LieEnd N) : 0 ≤ mx M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_mx (M : LieEnd N) (α β : LieIdx N) : |M α β| ≤ mx M := by
  unfold mx
  calc |M α β| ≤ ∑ β', |M α β'| :=
        Finset.single_le_sum (f := fun β' => |M α β'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ β)
    _ ≤ ∑ α', ∑ β', |M α' β'| :=
        Finset.single_le_sum (f := fun α' => ∑ β', |M α' β'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ α)

theorem mx_add_le (M M' : LieEnd N) : mx (M + M') ≤ mx M + mx M' := by
  unfold mx
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun β _ => abs_add_le _ _

theorem mx_zero : mx (0 : LieEnd N) = 0 := by simp [mx]

theorem mx_smul (r : ℝ) (M : LieEnd N) : mx (r • M) = |r| * mx M := by
  unfold mx
  simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

theorem mx_mul_le (M M' : LieEnd N) : mx (M * M') ≤ mx M * mx M' := by
  unfold mx
  simp only [Matrix.mul_apply]
  calc ∑ α, ∑ β, |∑ γ, M α γ * M' γ β| ≤ ∑ α, ∑ β, ∑ γ, |M α γ| * |M' γ β| := by
        refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp only [abs_mul]
    _ = ∑ α, ∑ γ, |M α γ| * ∑ β, |M' γ β| := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ α, ∑ γ, |M α γ| * ∑ γ', ∑ β, |M' γ' β| := by
        refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun γ _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Finset.single_le_sum (f := fun γ' => ∑ β, |M' γ' β|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ γ)
    _ = (∑ α, ∑ β, |M α β|) * ∑ γ', ∑ β, |M' γ' β| := by
        simp only [Finset.sum_mul]

theorem mx_sum_le {ι : Type*} (s : Finset ι) (F : ι → LieEnd N) : mx (∑ i ∈ s, F i) ≤ ∑ i ∈ s, mx (F i) :=
  Finset.le_sum_of_subadditive mx mx_zero.le mx_add_le s F

theorem mx_pow_le (M : LieEnd N) (k : ℕ) : mx (M ^ k) ≤ mx (1 : LieEnd N) * mx M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← mul_assoc]
    exact (mx_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (mx_nonneg _))

/-- `X ↦ (ad X)_{αβ}`. -/
def adL (α β : LieIdx N) : Lie N →ₗ[ℝ] ℝ where
  toFun X := adMat X α β
  map_add' X X' := by simp only [adMat, YMFlow.Lib.SUChart.adLie_eq, YMFlow.Lib.SUChart.br_add_left, inner_add_right]
  map_smul' r X := by simp only [adMat, YMFlow.Lib.SUChart.adLie_eq, YMFlow.Lib.SUChart.br_smul_left, inner_smul_right, smul_eq_mul, RingHom.id_apply]

/-- `K_A`, a bound of `mx(ad X)` for `‖X‖ ≤ 1`. -/
def KA (N : ℕ) : ℝ := ∑ α, ∑ β, ‖LinearMap.toContinuousLinearMap (adL (N := N) α β)‖

theorem KA_nonneg : 0 ≤ KA N :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ContinuousLinearMap.opNorm_nonneg _

end YMFlow.Lib.Taylor
