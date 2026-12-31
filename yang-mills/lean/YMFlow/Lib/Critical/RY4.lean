module

public import YMFlow.Lib.Torus.Torus08
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Series.Series02
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Poly.Poly02
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Paper.Defs.AppBGraph
public import YMFlow.Lib.Laplace.RQ12
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Paper.Defs.AppBGraph2
public import YMFlow.Paper.Defs.S11Crit
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Ward.RL1
public import YMFlow.M1.Defs.Event
public import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Critical.RY3

/-!
# YMFlow.Lib.Critical.RY4

Library subject `Critical`: shared declarations and the proof
declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.FieldEnergyS.ActL`
- `YMFlow.M3.Proofs.FieldEnergyS.PiT`
- `YMFlow.M3.Proofs.FieldEnergyS.CritT`
- `YMFlow.M3.Proofs.FieldEnergyS.CritC`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.FieldEnergyS.ActL`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
open YMFlow.Lib.Taylor (phiT Gc rB rv)
open YMFlow.Lib.OneStep (piX)

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_le_crd (v : Lie N) {D : ℝ} (h : ∀ α, |(inner ℝ (lieBasis N α) v : ℝ)| ≤ D) :
    ‖v‖ ≤ Fintype.card (LieIdx N) * D := by
  conv_lhs => rw [← (lieBasis N).sum_repr' v]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ D fun α _ => ?_).trans (by simp))
  rw [norm_smul, (lieBasis N).orthonormal.1 α, mul_one, Real.norm_eq_abs]
  exact h α

/-- The coefficients of a path in the fields and in the coordinates. -/
theorem crd_jetV {L : ℕ+} {γ : ℝ → Field (Torus L) (Lie N)} (hγ : ContDiffAt ℝ 2 γ 0) {j : ℕ} (hj : j ≤ 2) (hj' : 1 ≤ j)
    (ℓ : FLabT L N) : inner ℝ (lieBasis N ℓ.2) (jetV γ j ℓ.1) = crdJ γ j ℓ := by
  interval_cases j
  · exact (crdJ_one hγ ℓ).symm
  · exact (crdJ_two hγ ℓ).symm

theorem norm_piX_jet {L : ℕ+} {γ : ℝ → Field (Torus L) (Lie N)} (hγ : ContDiffAt ℝ 2 γ 0) {D t : ℝ} (hD : 0 ≤ D)
    (ht : 0 ≤ t) (h : ∀ n ≤ 2, ∀ ℓ : FLabT L N, |crdJ γ n ℓ| ≤ D * Real.exp (t * (pdist ℓ.1.1 0 : ℝ))) (x : Pt (Torus L))
    (S : Finset (Link ℤ)) {j : ℕ} (hj : j ≤ 2) (hj' : 1 ≤ j) :
    ‖piX x S (jetV γ j)‖ ≤ Fintype.card (LieIdx N) * D * Real.exp (t * ((pdist x 0 : ℝ) + dOrigin S)) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  rw [YMFlow.Lib.OneStep.piX_apply, mul_assoc]
  refine norm_le_crd _ fun α => ?_
  rw [crd_jetV hγ hj hj' (projLink L (l.1.1 + liftPt x, l.1.2), α)]
  refine (h j hj _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD)
  refine mul_le_mul_of_nonneg_left ?_ ht
  have h1 := pdist_tau_zero l.1.1 x
  have h2 := YMFlow.Lib.Taylor.pdist_le_dOrigin l.2
  exact_mod_cast (by omega : pdist (proj L (l.1.1 + liftPt x)) 0 ≤ pdist x 0 + dOrigin S)

theorem chJ_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ} (p : ℕ → E) {n : ℕ} (hn : n ≤ 2)
    (h : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j φ 0‖ ≤ 0) : chJ φ p n = 0 := by
  have h1 := abs_chJ_le (φ := φ) (p := p) (P := ‖p 1‖ + ‖p 2‖) h (by positivity) (fun j hj hj' => by
    have h1 := norm_nonneg (p 1)
    have h2 := norm_nonneg (p 2)
    interval_cases j <;> linarith) hn
  simp only [mul_zero, zero_mul] at h1
  exact abs_nonpos_iff.1 h1

section Bounds

variable {W : LocalTerms N c Cj} {L : ℕ → ℕ+} {d : ℕ} {δ C : ℝ}

/-- The arithmetic of the weights. -/
theorem wJ_arith {C w h' D t x o μ κ q : ℝ} {d : ℕ} (hC : 0 ≤ C) (hw : 0 ≤ w) (hD : 0 ≤ D) (ht : 0 ≤ t) (hx : 0 ≤ x) (ho : 0 ≤ o)
    (hμ : 2 * t ≤ μ) (hκ : 0 ≤ κ) (hq : q ≤ d * o) (hh : w * Real.exp ((μ + κ * d) * o) ≤ h') :
    2 * (C * w) * (1 + D * Real.exp (t * (x + o))) ^ 2 ≤
      2 * C * (1 + D) ^ 2 * h' * (Real.exp (μ * x) * Real.exp (-(κ * q))) := by
  have hxo : 0 ≤ t * (x + o) := by positivity
  have h1 : 1 ≤ Real.exp (t * (x + o)) := Real.one_le_exp hxo
  have h2 : (1 + D * Real.exp (t * (x + o))) ^ 2 ≤ (1 + D) ^ 2 * Real.exp (2 * t * (x + o)) := by
    have h3 : 1 + D * Real.exp (t * (x + o)) ≤ (1 + D) * Real.exp (t * (x + o)) := by nlinarith
    have h4 : Real.exp (2 * t * (x + o)) = Real.exp (t * (x + o)) ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [h4, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h3 2
  have h5 : Real.exp (2 * t * (x + o)) ≤ Real.exp ((μ + κ * d) * o) * (Real.exp (μ * x) * Real.exp (-(κ * q))) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have a1 := mul_le_mul_of_nonneg_right hμ (add_nonneg hx ho)
    have a2 := mul_le_mul_of_nonneg_left hq hκ
    linarith
  calc _ ≤ 2 * (C * w) * ((1 + D) ^ 2 * (Real.exp ((μ + κ * d) * o) * (Real.exp (μ * x) * Real.exp (-(κ * q))))) := by
        gcongr; exact h2.trans (by gcongr)
    _ = 2 * C * (1 + D) ^ 2 * (w * Real.exp ((μ + κ * d) * o)) * (Real.exp (μ * x) * Real.exp (-(κ * q))) := by ring
    _ ≤ _ := by gcongr

/-- **The bounds of the terms along paths.** -/
theorem wJ_star (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) (hδ : 0 < δ) (hC : 0 ≤ C) (hW : WTB W d 2 δ C)
    (χ : ∀ m, Pt (Torus (L m)) → Prop) {γ : ∀ m, ℝ → Field (Torus (L m)) (Lie N)}
    (hγ : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (γ m) 0) {θ M μ κ : ℝ} (hθ : 0 ≤ θ) (hM : 0 ≤ M)
    (hu : UDec (fSys N hL) θ M fun m => crdJ (γ m)) (hμ : 2 * (M * θ) ≤ μ) (hκ : 0 ≤ κ) (hc : μ + κ * d ≤ c / 2) {n : ℕ}
    (hn : n ≤ 2) :
    StarB μ κ (hWg W (4 * (d + 2)) (d + 2)) fun m (is : Fin d → FLabT (L m) N) x S =>
      wJ W (χ m) (jetV (γ m)) n is x S := by
  obtain ⟨D, hD, hu⟩ := hu
  set k : ℝ := (Fintype.card (LieIdx N) : ℝ)
  refine ⟨2 * C * (1 + k * D) ^ 2, by positivity, ?_⟩
  filter_upwards [hγ, hu] with m hγ hu is x S
  have h0 := hWg_nonneg W (4 * (d + 2)) (d + 2) S
  have hpos : 0 ≤ 2 * C * (1 + k * D) ^ 2 * hWg W (4 * (d + 2)) (d + 2) S *
      (Real.exp (μ * (pdist x 0 : ℝ)) * Real.exp (-(κ * cdT x is))) := by positivity
  unfold wJ
  split_ifs with hx
  swap
  · rw [abs_zero]; exact hpos
  by_cases hh : ∀ r, ∃ l ∈ S, projLink (L m) (l.1 + liftPt x, l.2) = lk is r
  · have ht : 0 ≤ M * θ := mul_nonneg hM hθ
    refine (abs_chJ_le (B := C * wh W (4 * (d + 2)) (d + 2) S) (fun j hj =>
      (phiT_bound hW hC x S is 0 (by simpa using hδ) j hj).2) (by positivity)
      (fun j hj hj' => norm_piX_jet hγ hD ht hu x S hj hj') hn).trans ?_
    refine wJ_arith hC (wh_nonneg W _ _ S) (by positivity) ht (Nat.cast_nonneg _) (Nat.cast_nonneg _) hμ hκ ?_
      (wh_exp_le W _ _ S (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
    unfold cdT
    refine (Finset.sum_le_card_nsmul _ _ (dOrigin S : ℝ) fun r _ => ?_).trans (by simp)
    obtain ⟨l, hl, he⟩ := hh r
    have h1 := pdist_tau_center l.1 x
    have h2 := YMFlow.Lib.Taylor.pdist_le_dOrigin hl
    have h3 : (is r).1.1 = proj (L m) (l.1 + liftPt x) := (congrArg Prod.fst he).symm
    rw [h3]
    exact_mod_cast h1.trans h2
  · push Not at hh
    obtain ⟨r, hr⟩ := hh
    rw [chJ_eq_zero _ hn fun j hj => ?_, abs_zero]
    · exact hpos
    · have h1 := (hW S 1 (bT x S (lk is) (bs is)) 0 (by simpa using hδ) j hj).2
      have h2 : ∏ i, ‖bT x S (lk is) (bs is) i‖ = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by rw [bT_eq_zero x S _ _ r hr, norm_zero])
      rwa [h2, mul_zero] at h1

end Bounds

/-! ## The limits -/

/-- The field on `ℤ⁴` with the coordinates `u j`. -/
def pZ (u : ℕ → FLab N → ℝ) (j : ℕ) : Field ℤ (Lie N) := fun e => ∑ α, u j (e, α) • lieBasis N α

/-- The limit of a term. -/
def wZ (W : LocalTerms N c Cj) (χ : Pt ℤ → Prop) (u : ℕ → FLab N → ℝ) (n : ℕ) {d : ℕ} (is : Fin d → FLab N) (x : Pt ℤ)
    (S : Finset (Link ℤ)) : ℝ :=
  if χ x then chJ (phiT (W.a S) S 1 (βd S x (lk is) (bs is))) (fun j => rB S x (pZ u j)) n else 0

section Limits

variable {L : ℕ → ℕ+} (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop)
include hL

omit hL in
theorem tau_proj (L : ℕ+) (y x : Pt ℤ) : proj L (y + liftPt (proj L x)) = proj L (y + x) := by
  rw [tau_pt, YMFlow.Lib.Misc.proj_add]

theorem projLink_eq_ev (e f : Link ℤ) : ∀ᶠ m in atTop, (projLink (L m) e = projLink (L m) f ↔ e = f) := by
  filter_upwards [proj_eq_ev hL e.1 f.1] with m hm
  unfold projLink
  rw [Prod.mk.injEq, hm, Prod.ext_iff]

/-- The directions of a fixed term at large tori. -/
theorem bT_ev {d : ℕ} (is : Fin d → FLab N) (x : Pt ℤ) (S : Finset (Link ℤ)) :
    ∀ᶠ m in atTop, bT (proj (L m) x) S (lk fun r => (fSys N hL).pr m (is r)) (bs fun r => (fSys N hL).pr m (is r)) =
      βd S x (lk is) (bs is) := by
  have h1 : ∀ᶠ m in atTop, ∀ r, ∀ l : S, (projLink (L m) (l.1.1 + x, l.1.2) = projLink (L m) (is r).1 ↔
      (l.1.1 + x, l.1.2) = (is r).1) :=
    eventually_all.2 fun r => eventually_all.2 fun l => projLink_eq_ev hL _ _
  filter_upwards [h1] with m hm
  funext r
  refine Prod.ext (funext fun l => ?_) rfl
  show piX (proj (L m) x) S (atLink (projLink (L m) (is r).1) (lieBasis N (is r).2)) l =
    atLink (is r).1 (lieBasis N (is r).2) (l.1.1 + x, l.1.2)
  rw [YMFlow.Lib.OneStep.piX_apply]
  have h2 : projLink (L m) (l.1.1 + liftPt (proj (L m) x), l.1.2) = projLink (L m) (l.1.1 + x, l.1.2) :=
    Prod.ext (tau_proj (L m) _ _) rfl
  rw [h2]
  unfold atLink
  by_cases h3 : ((l.1.1 + x, l.1.2) : Link ℤ) = (is r).1
  · rw [h3, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h3, Pi.single_eq_of_ne fun h => h3 ((hm r l).1 h)]

/-- The paths in the charts of a fixed term. -/
theorem piX_tendsto {γ : ∀ m, ℝ → Field (Torus (L m)) (Lie N)} (hγ : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (γ m) 0)
    {u : ℕ → FLab N → ℝ} (hu : UCvg (fSys N hL) (fun m => crdJ (γ m)) u) (x : Pt ℤ) (S : Finset (Link ℤ)) {j : ℕ}
    (hj : j ≤ 2) (hj' : 1 ≤ j) :
    Tendsto (fun m => piX (proj (L m) x) S (jetV (γ m) j)) atTop (𝓝 (rB S x (pZ u j))) := by
  refine tendsto_pi_nhds.2 fun l => ?_
  have h1 : Tendsto (fun m => ∑ α, crdJ (γ m) j ((fSys N hL).pr m ((l.1.1 + x, l.1.2), α)) • lieBasis N α) atTop
      (𝓝 (∑ α, u j ((l.1.1 + x, l.1.2), α) • lieBasis N α)) :=
    tendsto_finsetSum _ fun α _ => (hu j hj _).smul_const _
  refine h1.congr' ?_
  filter_upwards [hγ] with m hm
  rw [YMFlow.Lib.OneStep.piX_apply]
  have h2 : projLink (L m) (l.1.1 + liftPt (proj (L m) x), l.1.2) = projLink (L m) (l.1.1 + x, l.1.2) :=
    Prod.ext (tau_proj (L m) _ _) rfl
  rw [h2, ← (lieBasis N).sum_repr' (jetV (γ m) j (projLink (L m) (l.1.1 + x, l.1.2)))]
  exact Finset.sum_congr rfl fun α _ =>
    congrArg (· • lieBasis N α) (crd_jetV hm hj hj' (projLink (L m) (l.1.1 + x, l.1.2), α)).symm

/-- **The limits of the terms.** -/
theorem wJ_tendsto (W : LocalTerms N c Cj) {χ : ∀ m, Pt (Torus (L m)) → Prop} {χZ : Pt ℤ → Prop}
    (hχ : ∀ x, ∀ᶠ m in atTop, (χ m (proj (L m) x) ↔ χZ x)) {γ : ∀ m, ℝ → Field (Torus (L m)) (Lie N)}
    (hγ : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (γ m) 0) {u : ℕ → FLab N → ℝ}
    (hu : UCvg (fSys N hL) (fun m => crdJ (γ m)) u) {d n : ℕ} (hn : n ≤ 2) (is : Fin d → FLab N) (x : Pt ℤ)
    (S : Finset (Link ℤ)) :
    Tendsto (fun m => wJ W (χ m) (jetV (γ m)) n (fun r => (fSys N hL).pr m (is r)) (proj (L m) x) S) atTop
      (𝓝 (wZ W χZ u n is x S)) := by
  by_cases h : χZ x
  · have h1 := chJ_tendsto (phiT (W.a S) S 1 (βd S x (lk is) (bs is)))
      (fun j hj hj' => piX_tendsto hL hγ hu x S hj hj') hn
    unfold wZ
    rw [if_pos h]
    refine h1.congr' ?_
    filter_upwards [hχ x, bT_ev hL is x S] with m hm hb
    unfold wJ
    rw [if_pos (hm.2 h), hb]
  · unfold wZ
    rw [if_neg h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hχ x] with m hm
    unfold wJ
    rw [if_neg fun h' => h (hm.1 h')]

end Limits

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.PiT`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
variable {N : ℕ} {L : ℕ → ℕ+}

/-! ## Products of power series of functions -/

theorem two_le_inf : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

theorem taylorCoeff_mul2 {f g : ℝ → ℝ} {n : ℕ} (hn : n ≤ 2) (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    taylorCoeff n (fun s => f s * g s) =
      ∑ p ∈ Finset.antidiagonal n, taylorCoeff p.1 f * taylorCoeff p.2 g := by
  have h2 : (n : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hn
  rw [YMFlow.Lib.Misc.taylorCoeff_mul (hf.of_le h2) (hg.of_le h2),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => taylorCoeff i f * taylorCoeff j g]

theorem taylorCoeff_tsum_fin {B : Type} [Finite B] {f : B → ℝ → ℝ} {n : ℕ} (hn : n ≤ 2)
    (hf : ∀ j, ContDiffAt ℝ 2 (f j) 0) : taylorCoeff n (fun s => ∑' j, f j s) = ∑' j, taylorCoeff n (f j) := by
  haveI := Fintype.ofFinite B
  simp only [tsum_fintype]
  exact YMFlow.Lib.Taylor.taylorCoeff_sum_Output _ _ _ fun j _ => (hf j).of_le (by exact_mod_cast hn)

/-- The coefficients of a product of two matrices of functions. -/
theorem tc_cv {A B C : Type} [Finite B] {f : A → B → ℝ → ℝ} {g : B → C → ℝ → ℝ}
    (hf : ∀ i j, ContDiffAt ℝ 2 (f i j) 0) (hg : ∀ j k, ContDiffAt ℝ 2 (g j k) 0) {n : ℕ} (hn : n ≤ 2) (i : A) (k : C) :
    taylorCoeff n (fun s => ∑' j, f i j s * g j k s) =
      cv (fun n i j => taylorCoeff n (f i j)) (fun n j k => taylorCoeff n (g j k)) n i k := by
  rw [taylorCoeff_tsum_fin hn fun j => (hf i j).mul (hg j k)]
  exact tsum_congr fun j => taylorCoeff_mul2 hn (hf i j) (hg j k)

/-! ## Paths -/

/-- A path of fields on every torus of the sequence. -/
structure FPath (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) (θ M : ℝ)
    (γ : ∀ m, ℝ → Field (Torus (L m)) (Lie N)) (u : ℕ → FLab N → ℝ) : Prop where
  smooth : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (γ m) 0
  zero : ∀ᶠ m in atTop, γ m 0 = 0
  dec : UDec (fSys N hL) θ M fun m => crdJ (γ m)
  cvg : UCvg (fSys N hL) (fun m => crdJ (γ m)) u

section General

variable {I I' I'' : Type} {J J' J'' : ℕ → Type} {S : Sys L I J} {S' : Sys L I' J'} {S'' : Sys L I'' J''} {a θ M M' : ℝ}

theorem Dec.congr {t t' : ∀ m, ℕ → J m → J' m → ℝ} (h : Dec S S' a θ M t)
    (e : ∀ᶠ m in atTop, ∀ n ≤ 2, ∀ i j, t' m n i j = t m n i j) : Dec S S' a θ M t' := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D, hD, ?_⟩
  filter_upwards [h, e] with m hm he n hn i j
  rw [he n hn i j]; exact hm n hn i j

theorem Cvg.congr {t t' : ∀ m, ℕ → J m → J' m → ℝ} {u : ℕ → I → I' → ℝ} (h : Cvg S S' t u)
    (e : ∀ᶠ m in atTop, ∀ n ≤ 2, ∀ i j, t' m n i j = t m n i j) : Cvg S S' t' u := fun n hn i j =>
  (h n hn i j).congr' (by filter_upwards [e] with m he; exact (he n hn _ _).symm)

end General

/-- Coarse points and the projection. -/
theorem inCoarseT_proj {b : ℕ} {L : ℕ+} (hb : b ∣ (L : ℕ)) (x : Pt ℤ) : InCoarseT b (proj L x) ↔ InCoarseZ b x := by
  unfold InCoarseT InCoarseZ
  refine forall_congr' fun k => ?_
  have h1 : liftPt (proj L x) k = x k % ((L : ℕ) : ℤ) := by
    simp only [liftPt, proj]
    exact ZMod.val_intCast _
  have h2 : (b : ℤ) ∣ ((L : ℕ) : ℤ) := by exact_mod_cast hb
  rw [h1, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ h2]

section Gauge

end Gauge

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.CritT`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
variable {N : ℕ}

/-! ## Cells and diameters -/

/-- Fine distances from coarse ones. -/
theorem pdist_le_cellT {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (x y : Pt (Torus Lf)) :
    pdist x y ≤ b * pdist (M2.cellT b Lc x) (M2.cellT b Lc y) + b := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hL; exact Lf.pos.ne' hL
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  refine Finset.sup_le fun i _ => ?_
  set X : ℤ := ((x i).val : ℤ)
  set Y : ℤ := ((y i).val : ℤ)
  set m : ℤ := ZMod.valMinAbs (M2.cellT b Lc x i - M2.cellT b Lc y i)
  have e1 : ∀ z : Pt (Torus Lf), M2.cellT b Lc z i = ((((z i).val : ℤ) / b : ℤ) : ZMod (Lc : ℕ)) := fun z => by
    show (((z i).val / b : ℕ) : ZMod (Lc : ℕ)) = _
    rw [← Int.cast_natCast, Int.natCast_div]
  have h1 : ((X / b - Y / b : ℤ) : ZMod (Lc : ℕ)) = (m : ℤ) := by
    rw [ZMod.coe_valMinAbs, e1 x, e1 y]; push_cast; rfl
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have hX := Int.mul_ediv_add_emod X b
  have hY := Int.mul_ediv_add_emod Y b
  have e2 : ((Lf : ℕ) : ℤ) = b * Lc := by exact_mod_cast hL
  have h2 : x i - y i = ((b * m + (X % b - Y % b) : ℤ) : ZMod (Lf : ℕ)) := by
    have h3 : x i - y i = ((X - Y : ℤ) : ZMod (Lf : ℕ)) := by
      simp only [X, Y, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [h3]
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨k, ?_⟩
    rw [e2]
    linear_combination (b : ℤ) * hk + hX - hY
  have hm : (m : ℤ).natAbs ≤ pdist (M2.cellT b Lc x) (M2.cellT b Lc y) :=
    Finset.le_sup (f := fun i => CoordAbs.cabs (M2.cellT b Lc x i - M2.cellT b Lc y i)) (Finset.mem_univ i)
  show (ZMod.valMinAbs (x i - y i)).natAbs ≤ _
  rw [h2]
  refine (YMFlow.Lib.Graphs.natAbs_valMinAbs_cast_le _).trans ?_
  have r1 := Int.emod_nonneg X hb'.ne'
  have r2 := Int.emod_lt_of_pos X hb'
  have r3 := Int.emod_nonneg Y hb'.ne'
  have r4 := Int.emod_lt_of_pos Y hb'
  have h4 : (X % b - Y % b).natAbs ≤ b := by omega
  have h5 : (b * m + (X % b - Y % b) : ℤ).natAbs ≤ b * m.natAbs + (X % b - Y % b).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  refine h5.trans (Nat.add_le_add (Nat.mul_le_mul_left b hm) h4)

theorem cellT_zero (b : ℕ) (Lc Lf : ℕ+) : M2.cellT b Lc (0 : Pt (Torus Lf)) = 0 := by
  funext α
  show (((0 : ZMod (Lf : ℕ)).val / b : ℕ) : ZMod (Lc : ℕ)) = 0
  simp

/-- The diameter of one anchor and at most two links. -/
theorem exp_ptDiam_one {R : Type} [CommRing R] [CoordAbs R] {a c : ℝ} (ha : 0 ≤ a) (hc : 2 * a ≤ c) (x : Pt R)
    {n : ℕ} (hn : n ≤ 2) (fs : Fin n → Link R) :
    Real.exp (-(c * (M2.ptDiam (Fin.append ![x] fun i => (fs i).1) : ℝ))) ≤
      Real.exp (-(a * ∑ r, (pdist x (fs r).1 : ℝ))) := by
  rw [Real.exp_le_exp]
  set v := Fin.append ![x] fun i => (fs i).1
  have h2 : ∀ r, (pdist x (fs r).1 : ℝ) ≤ M2.ptDiam v := fun r => by
    have := Finset.le_sup (f := fun st : Fin (1 + n) × Fin (1 + n) => pdist (v st.1) (v st.2))
      (Finset.mem_univ (Fin.castAdd n 0, Fin.natAdd 1 r))
    simp only [v, Fin.append_left, Fin.append_right] at this
    exact_mod_cast this
  have h3 : ∑ r, (pdist x (fs r).1 : ℝ) ≤ n * (M2.ptDiam v : ℝ) := by
    calc _ ≤ ∑ _r : Fin n, (M2.ptDiam v : ℝ) := Finset.sum_le_sum fun r _ => h2 r
      _ = _ := by simp
  have h0 : (0 : ℝ) ≤ M2.ptDiam v := Nat.cast_nonneg _
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have h4 : (n : ℝ) * (M2.ptDiam v : ℝ) ≤ 2 * M2.ptDiam v := mul_le_mul_of_nonneg_right hn' h0
  have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) ha
  have h6 : 2 * a * (M2.ptDiam v : ℝ) ≤ c * M2.ptDiam v := mul_le_mul_of_nonneg_right hc h0
  linarith

/-- The diameter of two anchors and at most two links. -/
theorem exp_ptDiam_two {R : Type} [CommRing R] [CoordAbs R] {a a' c : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hc : a' + 2 * a ≤ c) (x x' : Pt R) {n : ℕ} (hn : n ≤ 2) (fs : Fin n → Link R) :
    Real.exp (-(c * (M2.ptDiam (Fin.append ![x, x'] fun i => (fs i).1) : ℝ))) ≤
      Real.exp (-(a' * (pdist x x' : ℝ))) * Real.exp (-(a * ∑ r, (pdist x (fs r).1 : ℝ))) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  set v := Fin.append ![x, x'] fun i => (fs i).1
  have hs : ∀ s t, pdist (v s) (v t) ≤ M2.ptDiam v := fun s t =>
    Finset.le_sup (f := fun st : Fin (2 + n) × Fin (2 + n) => pdist (v st.1) (v st.2)) (Finset.mem_univ (s, t))
  have h1 : (pdist x x' : ℝ) ≤ M2.ptDiam v := by
    have := hs (Fin.castAdd n 0) (Fin.castAdd n 1)
    simp only [v, Fin.append_left] at this
    exact_mod_cast this
  have h2 : ∀ r, (pdist x (fs r).1 : ℝ) ≤ M2.ptDiam v := fun r => by
    have := hs (Fin.castAdd n 0) (Fin.natAdd 2 r)
    simp only [v, Fin.append_left, Fin.append_right] at this
    exact_mod_cast this
  have h3 : ∑ r, (pdist x (fs r).1 : ℝ) ≤ n * (M2.ptDiam v : ℝ) := by
    calc _ ≤ ∑ _r : Fin n, (M2.ptDiam v : ℝ) := Finset.sum_le_sum fun r _ => h2 r
      _ = _ := by simp
  have h0 : (0 : ℝ) ≤ M2.ptDiam v := Nat.cast_nonneg _
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have h4 : (n : ℝ) * (M2.ptDiam v : ℝ) ≤ 2 * M2.ptDiam v := mul_le_mul_of_nonneg_right hn' h0
  have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) ha
  have h6 : (a' + 2 * a) * (M2.ptDiam v : ℝ) ≤ c * M2.ptDiam v := mul_le_mul_of_nonneg_right hc h0
  have h7 := mul_le_mul_of_nonneg_left h1 ha'
  linarith

/-! ## Coarse lines -/

/-- The line `s ↦ sA`. -/
theorem crdJ_line {R : Type} (A : Field R (Lie N)) (n : ℕ) (ℓ : Link R × LieIdx N) :
    crdJ (fun s : ℝ => s • A) n ℓ = if n = 1 then crd A ℓ else 0 := by
  have e : (fun s : ℝ => crd (s • A) ℓ) = fun s => crd A ℓ * s := by
    funext s; simp [crd, inner_smul_right]; ring
  unfold crdJ taylorCoeff
  rw [e]
  rcases n with _ | _ | n
  · simp
  · have h : HasDerivAt (fun s : ℝ => crd A ℓ * s) (crd A ℓ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (crd A ℓ)
    simp [iteratedDeriv_one, h.deriv]
  · have h1 : deriv (fun s : ℝ => crd A ℓ * s) = fun _ => crd A ℓ := by
      funext s
      simp
    rw [iteratedDeriv_succ', h1, iteratedDeriv_const]
    simp

theorem line_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E) :
    ContDiffAt ℝ 2 (fun s : ℝ => s • A) 0 := by fun_prop

/-- Growing coarse fields which converge. -/
structure CLine {Lc : ℕ → ℕ+} (hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop) (θ : ℝ)
    (A : ∀ m, Field (Torus (Lc m)) (Lie N)) (u : FLab N → ℝ) : Prop where
  dec : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ m in atTop, ∀ ℓ, |crd (A m) ℓ| ≤ D * Real.exp (θ * (fSys N hL).nT m ℓ)
  cvg : ∀ ℓ, Tendsto (fun m => crd (A m) ((fSys N hL).pr m ℓ)) atTop (𝓝 (u ℓ))

/-- The coefficients of the limit of a coarse line. -/
def lnJ (u : FLab N → ℝ) (n : ℕ) (ℓ : FLab N) : ℝ := if n = 1 then u ℓ else 0

section Line

variable {Lc : ℕ → ℕ+} {hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop} {θ : ℝ}
  {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {u : FLab N → ℝ}

theorem CLine.UDec (h : CLine hL θ A u) : UDec (fSys N hL) θ 1 fun m => crdJ fun s : ℝ => s • A m := by
  obtain ⟨D, hD, h⟩ := h.dec
  refine ⟨D, hD, h.mono fun m hm n _ ℓ => ?_⟩
  show |crdJ (fun s : ℝ => s • A m) n ℓ| ≤ _
  rw [crdJ_line, one_mul]
  split_ifs
  · exact hm ℓ
  · rw [abs_zero]; positivity

theorem CLine.UCvg (h : CLine hL θ A u) : UCvg (fSys N hL) (fun m => crdJ fun s : ℝ => s • A m) (lnJ u) := by
  intro n _ ℓ
  simp only [crdJ_line, lnJ]
  split_ifs
  · exact h.cvg ℓ
  · exact tendsto_const_nhds

end Line

/-! ## Critical families on a sequence of tori -/

/-- The fine sides. -/
def fS {ε : ℝ} (K : Construction N ε) (Lc : ℕ → ℕ+) (m : ℕ) : ℕ+ := K.fineSide (Lc m)

theorem fS_val {ε : ℝ} (K : Construction N ε) (Lc : ℕ → ℕ+) (m : ℕ) : (fS K Lc m : ℕ) = K.b * Lc m := rfl

theorem fS_tendsto {ε : ℝ} (K : Construction N ε) {Lc : ℕ → ℕ+} (h : Tendsto (fun m => (Lc m : ℕ)) atTop atTop) :
    Tendsto (fun m => (fS K Lc m : ℕ)) atTop atTop :=
  tendsto_atTop_mono (fun m => by
    rw [fS_val]; exact Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by norm_num) K.three_le_b)) h

variable {ε c : ℝ} {Cj : ℕ → ℝ}

/-- **The critical field on a sequence of tori and on `ℤ⁴`, with the bounds of l.criticalfield.** -/
structure CSeq (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ) (Lc : ℕ → ℕ+)
    (UZ : Field ℤ (SU N) → Field ℤ (SU N)) (CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ)
    (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)) (c₁ C₁ C₂ : ℕ → ℝ) : Prop where
  hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop
  r0 : 0 < r
  r'0 : 0 < r'
  log : ∀ V : SU N, absSU V ≤ r → expSU (logSU V) = V
  famZ : M2.IsCritFamZ K W0 r r' UZ CZ LZ
  famT : ∀ m, M2.IsCritFamT K W0 r r' (UT m)
  uniq : ∀ m, ∀ U, IsCriticalT K W0 r (1 : Field (Torus (Lc m)) (SU N)) U → U = UT m 1
  c10 : ∀ n, 0 < c₁ n
  bT : ∀ n m, M2.CritCoeff.BoundT K W0 r r' n (c₁ n) (C₁ n) (Lc m) (fS K Lc m)
  C20 : ∀ n, 0 < C₂ n
  cmp : ∀ n, M2.CritCoeff.Compare K W0 r r' n (C₂ n)

/-- The components of `log U_*` on the tori, in the coordinates `exp(B)`. -/
def uF (K : Construction N ε) {Lc : ℕ → ℕ+}
    (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)) (m : ℕ) (ℓ : FLabT (fS K Lc m) N) :
    Field (Torus (Lc m)) (Lie N) → ℝ :=
  fun B => inner ℝ (lieBasis N ℓ.2) (logSU (UT m (expField B) ℓ.1))

/-- The components of `log U_*` on `ℤ⁴`. -/
def uZ (UZ : Field ℤ (SU N) → Field ℤ (SU N)) (ℓ : FLab N) : Field ℤ (Lie N) → ℝ :=
  fun B => inner ℝ (lieBasis N ℓ.2) (logSU (UZ (expField B) ℓ.1))

/-- The path `s ↦ log U_*(exp(sA))`. -/
def gam (K : Construction N ε) {Lc : ℕ → ℕ+}
    (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N))
    (A : ∀ m, Field (Torus (Lc m)) (Lie N)) (m : ℕ) (s : ℝ) : Field (Torus (fS K Lc m)) (Lie N) :=
  fun e => logSU (UT m (expField (s • A m)) e)

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}

theorem hN1 (K : Construction N ε) : 1 ≤ N := by have := K.two_le_N; omega

theorem chart_one {R : Type} [CommRing R] (F : Field R (SU N) → ℝ) :
    M2.coarseChart F 1 = fun B : Field R (Lie N) => F (expField B) := by
  funext B; unfold M2.coarseChart; rw [expMul_one]

variable (h : CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂)
include h

theorem CSeq.one_lt (m : ℕ) (f : Link (Torus (Lc m))) : absSU ((1 : Field (Torus (Lc m)) (SU N)) f) < r' := by
  rw [Pi.one_apply, YMFlow.Lib.Critical.absSU_one (hN1 K)]; exact h.r'0

theorem CSeq.uT_bound {a : ℝ} (ha : 0 ≤ a) (hc : ∀ n ≤ 2, 2 * a ≤ c₁ n) (m : ℕ) (ℓ : FLabT (fS K Lc m) N) :
    CfB (cfT (uF K UT m ℓ)) (fun f => (pdist (M2.cellT K.b (Lc m) ℓ.1.1) f.1.1 : ℝ)) a (C3 C₁) := by
  intro n hn f
  have hb := ((h.bT n m) (UT m) (h.famT m) 1 (h.one_lt m)).1 ℓ.1 ℓ.2
  rw [chart_one] at hb
  have h1 := hb.2 (fun r => (f r).1) fun r => lieBasis N (f r).2
  have hp : ∏ i, ‖lieBasis N (f i).2‖ = 1 := Finset.prod_eq_one fun i _ => (lieBasis N).orthonormal.1 _
  rw [hp, mul_one] at h1
  have h2 : |cfT (uF K UT m ℓ) n f| ≤ _ := h1
  exact h2.trans (mul_le_mul (le_C3 C₁ hn) (exp_ptDiam_one ha (hc n hn) _ hn _) (Real.exp_pos _).le (C3_nonneg C₁))

theorem CSeq.uT_smooth (m : ℕ) (ℓ : FLabT (fS K Lc m) N) : ContDiffAt ℝ 2 (uF K UT m ℓ) 0 := by
  have hs : ∀ j : ℕ, SmoothSlicesAt j (uF K UT m ℓ) 0 := fun j => by
    have hb := (((h.bT j m) (UT m) (h.famT m) 1 (h.one_lt m)).1 ℓ.1 ℓ.2).1
    rwa [chart_one] at hb
  exact (YMFlow.Lib.Laplace.contDiffAt_of_smoothSlices hs).of_le two_le_inf

theorem CSeq.UT_one (H : HaarChart N) (m : ℕ) : UT m 1 = 1 :=
  (h.uniq m 1 (YMFlow.Lib.Laplace.isCriticalT_one H K W0 (Lc m) h.r0.le)).symm

omit h in
theorem fS_cp (m : ℕ) : (fS K Lc m : ℕ) = K.b * Lc m := rfl

theorem CSeq.hLf : Tendsto (fun m => (fS K Lc m : ℕ)) atTop atTop := fS_tendsto K h.hL

/-- The critical field has the logarithm as a chart near the flat field. -/
theorem CSeq.exp_gam (m : ℕ) (B : Field (Torus (Lc m)) (Lie N)) (hB : ∀ f, absSU (expField B f) ≤ r') (e) :
    expSU (logSU (UT m (expField B) e)) = UT m (expField B) e := by
  have hN := hN1 K
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := h.famT m _ hB
  by_cases he : inTreeT K.b e
  · rw [h1 e he, YMFlow.Lib.SUChart.logSU_one, YMFlow.Lib.SUChart.expSU_zero']
  · exact h.log _ (h2 e he)

theorem CSeq.near_one (m : ℕ) (A : Field (Torus (Lc m)) (Lie N)) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ f, absSU (expField (s • A) f) ≤ r' := by
  have hN := hN1 K
  refine eventually_all.2 fun f => ?_
  have hc : Tendsto (fun s : ℝ => ‖s • A f‖) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => ‖s • A f‖ := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [hc.eventually (gt_mem_nhds h.r'0)] with s hs
  exact (YMFlow.Lib.SUChart.absSU_expSU_le hN _).trans hs.le

/-- The fine path in the group. -/
theorem CSeq.gam_exp (A : ∀ m, Field (Torus (Lc m)) (Lie N)) (m : ℕ) :
    ∀ᶠ s : ℝ in 𝓝 0, expField (gam K UT A m s) = UT m (expField (s • A m)) := by
  filter_upwards [h.near_one m (A m)] with s hs
  funext e
  exact h.exp_gam m _ hs e

theorem CSeq.gam_zero (H : HaarChart N) (A : ∀ m, Field (Torus (Lc m)) (Lie N)) (m : ℕ) : gam K UT A m 0 = 0 := by
  funext e
  have h1 : expField ((0 : ℝ) • A m) = 1 := by
    funext f; simp [expField, YMFlow.Lib.SUChart.expSU_zero']
  unfold gam
  rw [h1, h.UT_one H]
  exact YMFlow.Lib.SUChart.logSU_one

theorem CSeq.gam_smooth (A : ∀ m, Field (Torus (Lc m)) (Lie N)) (m : ℕ) : ContDiffAt ℝ 2 (gam K UT A m) 0 := by
  refine contDiffAt_pi.2 fun e => ?_
  have e1 : (fun s : ℝ => gam K UT A m s e) = fun s => ∑ α, uF K UT m (e, α) (s • A m) • lieBasis N α := by
    funext s
    exact ((lieBasis N).sum_repr _).symm.trans
      (Finset.sum_congr rfl fun α _ => by rw [OrthonormalBasis.repr_apply_apply]; rfl)
  rw [e1]
  refine ContDiffAt.sum fun α _ => ContDiffAt.fun_smul ?_ contDiffAt_const
  refine ContDiffAt.comp (g := uF K UT m (e, α)) (0 : ℝ) ?_ (line_smooth _)
  simpa using h.uT_smooth m (e, α)

/-- The coefficients of the fine path. -/
theorem CSeq.gam_crdJ (A : ∀ m, Field (Torus (Lc m)) (Lie N)) (m : ℕ) {n : ℕ} (hn : n ≤ 2)
    (ℓ : FLabT (fS K Lc m) N) :
    crdJ (gam K UT A m) n ℓ = insJ (cfT (uF K UT m ℓ)) (crdJ fun s : ℝ => s • A m) n := by
  rw [← tc_ins (h.uT_smooth m ℓ) (line_smooth _) (by simp) hn]
  rfl

variable {θ : ℝ} {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {u : FLab N → ℝ}

theorem CSeq.nT_cell (m : ℕ) (ℓ : FLabT (fS K Lc m) N) (f : FLabT (Lc m) N) :
    (fSys N h.hL).nT m f ≤ (fSys N h.hLf).nT m ℓ + (pdist (M2.cellT K.b (Lc m) ℓ.1.1) f.1.1 : ℝ) := by
  have h1 := YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps f.1.1 (M2.cellT K.b (Lc m) ℓ.1.1) 0
  have h2 := YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps (M2.cellT K.b (Lc m) ℓ.1.1) f.1.1
  have h3 := YMFlow.Lib.LatticeSym.pdist_cellT_le (fS_cp m) ℓ.1.1 0
  rw [cellT_zero] at h3
  have : pdist f.1.1 0 ≤ pdist ℓ.1.1 0 + pdist (M2.cellT K.b (Lc m) ℓ.1.1) f.1.1 := by omega
  show ((pdist f.1.1 0 : ℕ) : ℝ) ≤ ((pdist ℓ.1.1 0 : ℕ) : ℝ) + _
  exact_mod_cast this

theorem CSeq.gam_UDec (hA : CLine h.hL θ A u) {a : ℝ} (hθ : 0 < θ) (ha : 2 * θ ≤ a) (hc : ∀ n ≤ 2, 2 * a ≤ c₁ n) :
    UDec (fSys N h.hLf) θ 4 fun m => crdJ (gam K UT A m) := by
  obtain ⟨D, hD, hv⟩ := hA.UDec
  obtain ⟨E, hE, hb⟩ := abs_insJ_le (fSys N h.hL) (M := 1) hθ zero_le_one (a := a) (by linarith)
  refine ⟨E * C3 C₁ * (1 + D) ^ 2, mul_nonneg (mul_nonneg hE (C3_nonneg _)) (sq_nonneg _), ?_⟩
  filter_upwards [hv] with m hm n hn ℓ
  show |crdJ (gam K UT A m) n ℓ| ≤ _
  rw [h.gam_crdJ A m hn ℓ]
  refine (hb m _ _ _ _ D ((fSys N h.hLf).nT m ℓ) (C3_nonneg C₁) hD ((fSys N h.hLf).nT_nonneg m ℓ)
    (fun _ => Nat.cast_nonneg _) (h.nT_cell m ℓ) (h.uT_bound (by linarith) hc m ℓ) hm n hn).trans (le_of_eq ?_)
  ring_nf

/-- The derivatives of `log U_*` on the tori converge to those on `ℤ⁴`. -/
theorem CSeq.uT_tendsto (n : ℕ) (f : Fin n → FLab N) (ℓ : FLab N) :
    Tendsto (fun m => cfT (uF K UT m ((fSys N h.hLf).pr m ℓ)) n fun r => (fSys N h.hL).pr m (f r)) atTop
      (𝓝 (cfT (uZ UZ ℓ) n f)) := by
  have hL' : Tendsto (fun m => ((Lc m : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.hL
  have h0 : Tendsto (fun m => C₂ n * Real.exp (-(((Lc m : ℕ) : ℝ) / C₂ n))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hL'.atTop_div_const (h.C20 n))).const_mul (C₂ n)
    simpa using this
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ h0
  set d := M2.ptDiam (Fin.append ![M2.cellZ K.b ℓ.1.1] fun i => (f i).1.1)
  filter_upwards [hL'.eventually_ge_atTop (2 * (d : ℝ))] with m hm
  have hc := (h.cmp n UZ CZ LZ h.famZ (Lc m) (fS K Lc m) (fS_cp m) (UT m) (h.famT m) (fun r => (f r).1)
    (fun r => lieBasis N (f r).2) fun i => ((lieBasis N).orthonormal.1 _).le).1 ℓ.1 ℓ.2 (by linarith)
  rw [chart_one, chart_one, abs_sub_comm] at hc
  rw [Real.norm_eq_abs]
  exact hc

/-- **The limit of the fine path.** -/
def ulim (UZ : Field ℤ (SU N) → Field ℤ (SU N)) (u : FLab N → ℝ) (n : ℕ) (ℓ : FLab N) : ℝ :=
  insJ (cfT (uZ UZ ℓ)) (lnJ u) n

theorem CSeq.gam_UCvg (hA : CLine h.hL θ A u) {a : ℝ} (hθ : 0 < θ) (ha : 2 * θ ≤ a) (hc : ∀ n ≤ 2, 2 * a ≤ c₁ n) :
    UCvg (fSys N h.hLf) (fun m => crdJ (gam K UT A m)) (ulim UZ u) := by
  intro n hn ℓ
  have h1 := insJ_tendsto (fSys N h.hL) (M := 1) (a := a) hθ zero_le_one (by linarith)
    (c := fun m => cfT (uF K UT m ((fSys N h.hLf).pr m ℓ))) (c' := cfT (uZ UZ ℓ))
    (δ := fun m f => (pdist (M2.cellT K.b (Lc m) ((fSys N h.hLf).pr m ℓ).1.1) f.1.1 : ℝ))
    (x := (pdist ℓ.1.1 0 : ℝ)) (C3_nonneg C₁)
    (fun _ _ => Nat.cast_nonneg _) (fun m f => (h.nT_cell m _ f).trans (by
      have : (fSys N h.hLf).nT m ((fSys N h.hLf).pr m ℓ) ≤ (pdist ℓ.1.1 0 : ℝ) := (fSys N h.hLf).nT_pr_le m ℓ
      linarith))
    (Eventually.of_forall fun m => h.uT_bound (by linarith) hc m _) hA.UDec (fun n _ f => h.uT_tendsto n f ℓ)
    hA.UCvg hn
  refine h1.congr fun m => ?_
  exact (h.gam_crdJ A m hn _).symm

/-- **The critical field along coarse lines is a path in the sense of `FPath`.** -/
theorem CSeq.fpath (H : HaarChart N) (hA : CLine h.hL θ A u) {a : ℝ} (hθ : 0 < θ) (ha : 2 * θ ≤ a)
    (hc : ∀ n ≤ 2, 2 * a ≤ c₁ n) : FPath h.hLf θ 4 (gam K UT A) (ulim UZ u) where
  smooth := Eventually.of_forall fun m => h.gam_smooth A m
  zero := Eventually.of_forall fun m => h.gam_zero H A m
  dec := h.gam_UDec hA hθ ha hc
  cvg := h.gam_UCvg hA hθ ha hc

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.CritC`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- `𝒢^𝒯` at `U_*(exp(B))` on the tori. -/
def tF (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc : ℕ → ℕ+}
    (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)) (m : ℕ) (i j : FLabT (fS K Lc m) N) :
    Field (Torus (Lc m)) (Lie N) → ℝ :=
  fun B => treeInvT K W0 (expField B) (UT m (expField B)) i j

/-- `𝒞` on `ℤ⁴`, extended by zero. -/
def tZ (K : Construction N ε) (CZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (i j : FLab N) :
    Field ℤ (Lie N) → ℝ :=
  fun B => if h : ¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1 then CZ (expField B) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem cfT_zero {R : Type} [DecidableEq R] (n : ℕ) (f : Fin n → Link R × LieIdx N) :
    cfT (fun _ : Field R (Lie N) => (0 : ℝ)) n f = 0 := by
  unfold cfT dirDeriv; simp

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  (h : CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂)

omit h in
theorem tF_free (m : ℕ) (i j : FLabT (fS K Lc m) N) (hh : ¬ inTreeT K.b i.1 ∧ ¬ inTreeT K.b j.1) :
    tF K W0 UT m i j = fun B => CfieldT K W0 (expField B) (UT m (expField B)) ⟨i, hh.1⟩ ⟨j, hh.2⟩ := by
  funext B; unfold tF treeInvT; rw [dif_pos hh]

omit h in
theorem tF_not (m : ℕ) (i j : FLabT (fS K Lc m) N) (hh : ¬ (¬ inTreeT K.b i.1 ∧ ¬ inTreeT K.b j.1)) :
    tF K W0 UT m i j = fun _ => 0 := by
  funext B; unfold tF treeInvT; rw [dif_neg hh]

omit h in
/-- The decay in fine distances. -/
theorem exp_cell_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) (x y : Pt (Torus (fS K Lc m))) :
    Real.exp (-(a * K.b * (pdist (M2.cellT K.b (Lc m) x) (M2.cellT K.b (Lc m) y) : ℝ))) ≤
      Real.exp (a * K.b) * Real.exp (-(a * (pdist x y : ℝ))) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : (pdist x y : ℝ) ≤ K.b * pdist (M2.cellT K.b (Lc m) x) (M2.cellT K.b (Lc m) y) + K.b := by
    exact_mod_cast pdist_le_cellT (fS_cp m) x y
  have := mul_le_mul_of_nonneg_left h1 ha
  linarith

include h

theorem CSeq.tF_smooth (m : ℕ) (i j : FLabT (fS K Lc m) N) : ContDiffAt ℝ 2 (tF K W0 UT m i j) 0 := by
  by_cases hh : ¬ inTreeT K.b i.1 ∧ ¬ inTreeT K.b j.1
  · rw [tF_free m i j hh]
    refine (YMFlow.Lib.Laplace.contDiffAt_of_smoothSlices fun q => ?_).of_le two_le_inf
    have hb := ((((h.bT q m) (UT m) (h.famT m) 1 (h.one_lt m)).2 ⟨i, hh.1⟩ ⟨j, hh.2⟩).2.1).1
    rwa [chart_one] at hb
  · rw [tF_not m i j hh]; exact contDiffAt_const

theorem CSeq.tF_bound {a : ℝ} (ha : 0 ≤ a) (hc : ∀ n ≤ 2, a * K.b + 2 * a ≤ c₁ n) (m : ℕ)
    (i j : FLabT (fS K Lc m) N) :
    CfB (cfT (tF K W0 UT m i j)) (fun f => (pdist (M2.cellT K.b (Lc m) i.1.1) f.1.1 : ℝ)) a
      (C3 C₁ * Real.exp (a * K.b) * Real.exp (-(a * dT (fSys N h.hLf) (fSys N h.hLf) m i j))) := by
  intro n hn f
  have hC := C3_nonneg C₁
  by_cases hh : ¬ inTreeT K.b i.1 ∧ ¬ inTreeT K.b j.1
  · rw [tF_free m i j hh]
    have hb := (((h.bT n m) (UT m) (h.famT m) 1 (h.one_lt m)).2 ⟨i, hh.1⟩ ⟨j, hh.2⟩).2.1
    rw [chart_one] at hb
    have h1 := hb.2 (fun r => (f r).1) fun r => lieBasis N (f r).2
    have hp : ∏ i, ‖lieBasis N (f i).2‖ = 1 := Finset.prod_eq_one fun i _ => (lieBasis N).orthonormal.1 _
    rw [hp, mul_one] at h1
    refine le_trans h1 ((mul_le_mul (le_C3 C₁ hn) (exp_ptDiam_two ha (mul_nonneg ha (Nat.cast_nonneg K.b))
      (hc n hn) _ _ hn _) (Real.exp_pos _).le hC).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [mul_assoc (C3 C₁)]
    exact mul_le_mul_of_nonneg_left (exp_cell_le ha m i.1.1 j.1.1) hC
  · rw [tF_not m i j hh, cfT_zero, abs_zero]; positivity

/-- The coefficients of `𝒞` on the tori converge to those on `ℤ⁴`. -/
theorem CSeq.tF_tendsto (n : ℕ) (f : Fin n → FLab N) (i j : FLab N) :
    Tendsto (fun m => cfT (tF K W0 UT m ((fSys N h.hLf).pr m i) ((fSys N h.hLf).pr m j)) n
      fun r => (fSys N h.hL).pr m (f r)) atTop (𝓝 (cfT (tZ K CZ i j) n f)) := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have hp : ∀ m (e : Link ℤ), inTreeT K.b (projLink (fS K Lc m) e) ↔ inTree K.b e := fun m e =>
    YMFlow.Lib.Graphs.inTreeT_projLink_iff (b := K.b) (Dvd.intro _ rfl) e
  by_cases hh : ¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1
  · have hL' : Tendsto (fun m => ((Lc m : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.hL
    have h0 : Tendsto (fun m => C₂ n * Real.exp (-(((Lc m : ℕ) : ℝ) / C₂ n))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hL'.atTop_div_const (h.C20 n))).const_mul (C₂ n)
      simpa using this
    have hZ : tZ K CZ i j = fun B => CZ (expField B) ⟨i, hh.1⟩ ⟨j, hh.2⟩ := by
      funext B; unfold tZ; rw [dif_pos hh]
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ h0
    set d := M2.ptDiam (Fin.append ![M2.cellZ K.b i.1.1, M2.cellZ K.b j.1.1] fun i => (f i).1.1)
    filter_upwards [hL'.eventually_ge_atTop (2 * (d : ℝ))] with m hm
    have hT : ¬ inTreeT K.b ((fSys N h.hLf).pr m i).1 ∧ ¬ inTreeT K.b ((fSys N h.hLf).pr m j).1 :=
      ⟨fun x => hh.1 ((hp m i.1).1 x), fun x => hh.2 ((hp m j.1).1 x)⟩
    have hc := ((h.cmp n UZ CZ LZ h.famZ (Lc m) (fS K Lc m) (fS_cp m) (UT m) (h.famT m) (fun r => (f r).1)
      (fun r => lieBasis N (f r).2) fun i => ((lieBasis N).orthonormal.1 _).le).2 ⟨i, hh.1⟩ ⟨j, hh.2⟩
        ⟨(fSys N h.hLf).pr m i, hT.1⟩ ⟨(fSys N h.hLf).pr m j, hT.2⟩ rfl rfl (by linarith)).2.1
    rw [chart_one, chart_one, abs_sub_comm] at hc
    rw [Real.norm_eq_abs, tF_free m _ _ hT, hZ]
    exact hc
  · have hZ : tZ K CZ i j = fun _ => 0 := by funext B; unfold tZ; rw [dif_neg hh]
    rw [hZ, cfT_zero]
    refine tendsto_const_nhds.congr fun m => ?_
    have hT : ¬ (¬ inTreeT K.b ((fSys N h.hLf).pr m i).1 ∧ ¬ inTreeT K.b ((fSys N h.hLf).pr m j).1) := fun x =>
      hh ⟨fun y => x.1 ((hp m i.1).2 y), fun y => x.2 ((hp m j.1).2 y)⟩
    rw [tF_not m _ _ hT, cfT_zero]

omit h in
/-- The coefficients along coarse lines of a family of functions of the coarse field. -/
def CJ {J J' : ℕ → Type} (F : ∀ m, J m → J' m → Field (Torus (Lc m)) (Lie N) → ℝ)
    (A : ∀ m, Field (Torus (Lc m)) (Lie N)) (m n : ℕ) (i : J m) (j : J' m) : ℝ :=
  taylorCoeff n fun s : ℝ => F m i j (s • A m)

variable {θ : ℝ} {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {u : FLab N → ℝ}

omit h in
/-- The limit of the coefficients of `𝒢^𝒯`. -/
def tZJ (K : Construction N ε) (CZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (u : FLab N → ℝ)
    (n : ℕ) (i j : FLab N) : ℝ := insJ (cfT (tZ K CZ i j)) (lnJ u) n

theorem CSeq.CJ_eq (m : ℕ) {n : ℕ} (hn : n ≤ 2) (i j : FLabT (fS K Lc m) N) :
    CJ (tF K W0 UT) A m n i j = insJ (cfT (tF K W0 UT m i j)) (crdJ fun s : ℝ => s • A m) n :=
  tc_ins (h.tF_smooth m i j) (line_smooth _) (by simp) hn

/-- **The coefficients of `𝒢^𝒯` along coarse lines.** -/
theorem CSeq.CJ_both (hA : CLine h.hL θ A u) {a : ℝ} (hθ : 0 < θ) (ha : 2 * θ ≤ a)
    (hc : ∀ n ≤ 2, a * K.b + 2 * a ≤ c₁ n) :
    Dec (fSys N h.hLf) (fSys N h.hLf) a θ 4 (CJ (tF K W0 UT) A) ∧
      Cvg (fSys N h.hLf) (fSys N h.hLf) (CJ (tF K W0 UT) A) (tZJ K CZ u) := by
  have ha0 : 0 ≤ a := by linarith
  have hd := ins_Dec (fSys N h.hLf) (fSys N h.hLf) (fSys N h.hL) (M := 1) hθ zero_le_one (a := a) (by linarith)
    (cf := fun m n f i j => cfT (tF K W0 UT m i j) n f)
    (fun m i f => (pdist (M2.cellT K.b (Lc m) i.1.1) f.1.1 : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
    (fun m => h.nT_cell m) (mul_nonneg (C3_nonneg C₁) (Real.exp_pos (a * K.b)).le)
    (Eventually.of_forall fun m => h.tF_bound ha0 hc m) hA.UDec
  have hv := ins_Cvg (fSys N h.hLf) (fSys N h.hLf) (fSys N h.hL) (M := 1) ha0 hθ zero_le_one (a := a) (by linarith)
    (cf := fun m n f i j => cfT (tF K W0 UT m i j) n f) (cf' := fun n f i j => cfT (tZ K CZ i j) n f)
    (fun m i f => (pdist (M2.cellT K.b (Lc m) i.1.1) f.1.1 : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
    (fun m => h.nT_cell m) (mul_nonneg (C3_nonneg C₁) (Real.exp_pos (a * K.b)).le)
    (Eventually.of_forall fun m => h.tF_bound ha0 hc m) hA.UDec hA.UCvg fun n _ f i j => h.tF_tendsto n f i j
  rw [show (2 : ℝ) * (1 + 1) = 4 by norm_num] at hd
  exact ⟨hd.congr (Eventually.of_forall fun m n hn i j => h.CJ_eq m hn i j),
    hv.congr (Eventually.of_forall fun m n hn i j => h.CJ_eq m hn i j)⟩

end YMFlow.Lib.Critical

end
