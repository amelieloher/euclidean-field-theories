module

public import YMFlow.Paper.Defs.AppBGraph
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Event
public import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Ward.RL1
public import YMFlow.Paper.Defs.AppBGraph2

/-!
# YMFlow.Lib.Critical.RY1

Library subject `Critical`: shared declarations and the proof
declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.FieldEnergyS.Flat`
- `YMFlow.M3.Proofs.FieldEnergyS.Chart`
- `YMFlow.M3.Proofs.FieldEnergyS.HessW`
- `YMFlow.M3.Proofs.FieldEnergyS.HessR`
- `YMFlow.M3.Proofs.FieldEnergyS.Sites`
- `YMFlow.M3.Proofs.FieldEnergyS.JetIns`
- `YMFlow.M3.Proofs.FieldEnergyS.Chain`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.FieldEnergyS.Flat`
section

open scoped ENNReal

namespace YMFlow.Lib.Critical
variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

omit [CommRing R] [DecidableEq R] in
/-- `exp(A)·1 = exp(A)`. -/
theorem expMul_one (A : Field R (Lie N)) : expMul A 1 = expField A := by
  funext e
  simp [expMul, expField]

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.Chart`
section

open scoped ENNReal

namespace YMFlow.Lib.Critical
variable {N : ℕ}

/-- The weight `e^{-c|e|}` of a link. -/
def wl (c : ℝ) (e : Link ℤ) : ℝ := Real.exp (-(c * (pdist e.1 0 : ℝ)))

theorem summable_wl {c : ℝ} (hc : 0 < c) : Summable (wl c) := YMFlow.Lib.Series.summable_exp_link hc

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.HessW`
section

open scoped ENNReal Topology
open Filter Set

namespace YMFlow.Lib.Critical
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## Weighted sums over the terms of a local action -/

/-- `(1 + d(S))^k e^{c d(S)/2} ‖a_S‖_{C^j}`. -/
def hWg (W : LocalTerms N c Cj) (k j : ℕ) (S : Finset (Link ℤ)) : ℝ :=
  (1 + (dOrigin S : ℝ)) ^ k * Real.exp (c / 2 * dOrigin S) * (cNorm (W.a S) S j).toReal

theorem hWg_nonneg (W : LocalTerms N c Cj) (k j : ℕ) (S : Finset (Link ℤ)) : 0 ≤ hWg W k j S := by
  unfold hWg; positivity

theorem summable_hWg (W : LocalTerms N c Cj) (k j : ℕ) :
    Summable fun σ : (Σ S : Finset (Link ℤ), ↥S) => hWg W k j σ.1 := by
  refine (summable_sigma_of_nonneg fun σ => hWg_nonneg W k j σ.1).2 ⟨fun _ => Summable.of_finite, ?_⟩
  have h : ∀ S : Finset (Link ℤ), ∑' _ : ↥S, hWg W k j S = (S.card : ℝ) * hWg W k j S := fun S => by
    rw [tsum_fintype]; simp
  simp only [h]
  have hs := ENNReal.summable_toReal (YMFlow.Lib.OneStep.weighted_ne_top W j)
  have hc := W.c_pos
  refine Summable.of_nonneg_of_le (fun S => mul_nonneg (Nat.cast_nonneg _) (hWg_nonneg W k j S)) (fun S => ?_)
    (hs.mul_left (64 * YMFlow.Lib.Series.powA (k + 4) (c / 2)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  set d : ℝ := (dOrigin S : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h1 := YMFlow.Lib.Series.pow_exp_le (k + 4) (c := c / 2) (by positivity) hd
  have h2 : Real.exp (-(c / 2 / 2 * d)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hp := YMFlow.Lib.Series.powA_nonneg (k + 4) (c := c / 2) (by positivity)
  have h3 : (1 + d) ^ (k + 4) * Real.exp (c / 2 * d) ≤ YMFlow.Lib.Series.powA (k + 4) (c / 2) * Real.exp (c * d) := by
    have e1 : Real.exp (c * d) = Real.exp (c / 2 * d) * Real.exp (c / 2 * d) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(c / 2 * d)) * Real.exp (c / 2 * d) = 1 := by
      rw [← Real.exp_add]; simp
    have e3 : (1 + d) ^ (k + 4) = (1 + d) ^ (k + 4) * Real.exp (-(c / 2 * d)) * Real.exp (c / 2 * d) := by
      rw [mul_assoc, e2, mul_one]
    rw [e3, e1]
    have : (1 + d) ^ (k + 4) * Real.exp (-(c / 2 * d)) ≤ YMFlow.Lib.Series.powA (k + 4) (c / 2) := by nlinarith
    have hE := Real.exp_pos (c / 2 * d)
    calc (1 + d) ^ (k + 4) * Real.exp (-(c / 2 * d)) * Real.exp (c / 2 * d) * Real.exp (c / 2 * d)
        ≤ YMFlow.Lib.Series.powA (k + 4) (c / 2) * Real.exp (c / 2 * d) * Real.exp (c / 2 * d) := by gcongr
      _ = _ := by ring
  have hcard := YMFlow.Lib.Graphs.card_le_ball_CriticalField S
  have hN := ENNReal.toReal_nonneg (a := cNorm (W.a S) S j)
  unfold hWg
  calc (S.card : ℝ) * ((1 + d) ^ k * Real.exp (c / 2 * d) * (cNorm (W.a S) S j).toReal)
      ≤ 64 * (1 + d) ^ 4 * ((1 + d) ^ k * Real.exp (c / 2 * d) * (cNorm (W.a S) S j).toReal) := by
        gcongr
    _ = 64 * ((1 + d) ^ (k + 4) * Real.exp (c / 2 * d)) * (cNorm (W.a S) S j).toReal := by ring
    _ ≤ 64 * (YMFlow.Lib.Series.powA (k + 4) (c / 2) * Real.exp (c * d)) * (cNorm (W.a S) S j).toReal := by
        gcongr
    _ = _ := by ring

/-- `Σ_S |S| hWg(S)`. -/
def MWg (W : LocalTerms N c Cj) (k j : ℕ) : ℝ := ∑' σ : (Σ S : Finset (Link ℤ), ↥S), hWg W k j σ.1

/-- `hWg` on the terms with `e - x ∈ S`. -/
def hQg (W : LocalTerms N c Cj) (k j : ℕ) (e : Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  if ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2 then hWg W k j q.2 else 0

theorem hQg_sum (W : LocalTerms N c Cj) (k j : ℕ) (e : Link ℤ) :
    Summable (hQg W k j e) ∧ ∑' q, hQg W k j e q ≤ MWg W k j := by
  let T := {q : Pt ℤ × Finset (Link ℤ) // ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2}
  let ι : T → (Σ S : Finset (Link ℤ), ↥S) := fun t => ⟨t.1.2, ⟨(e.1 - t.1.1, e.2), t.2⟩⟩
  have hι : Function.Injective ι := by
    rintro ⟨⟨x₁, X₁⟩, h₁⟩ ⟨⟨x₂, X₂⟩, h₂⟩ h
    have hX : X₁ = X₂ := congrArg Sigma.fst h
    subst hX
    have h' := congrArg (fun σ : (Σ X : Finset (Link ℤ), ↥X) => (σ.2 : Link ℤ)) h
    simp only [ι, Prod.mk.injEq, sub_right_inj, and_true] at h'
    subst h'
    rfl
  have hcoe : Function.Injective (fun t : T => t.1) := Subtype.val_injective
  have hrange : ∀ q ∉ Set.range (fun t : T => t.1), hQg W k j e q = 0 := by
    intro q hq
    unfold hQg
    rw [if_neg]
    intro hm
    exact hq ⟨⟨q, hm⟩, rfl⟩
  have hcomp : (hQg W k j e ∘ fun t : T => t.1) = (fun σ : (Σ S : Finset (Link ℤ), ↥S) => hWg W k j σ.1) ∘ ι := by
    funext t
    simp only [Function.comp, hQg, ι, if_pos t.2]
  have hs : Summable (hQg W k j e ∘ fun t : T => t.1) := by
    rw [hcomp]
    exact (summable_hWg W k j).comp_injective hι
  refine ⟨(hcoe.summable_iff hrange).1 hs, ?_⟩
  have hsupp : Function.support (hQg W k j e) ⊆ Set.range (fun t : T => t.1) := by
    intro q hq
    by_contra h
    exact hq (hrange q h)
  rw [← hcoe.tsum_eq hsupp]
  change ∑' t : T, (hQg W k j e ∘ fun t : T => t.1) t ≤ _
  rw [hcomp]
  exact (summable_hWg W k j).comp_injective hι |>.tsum_le_tsum_of_inj ι hι
    (fun σ _ => hWg_nonneg W k j σ.1) (fun _ => le_rfl) (summable_hWg W k j)

/-! ## The W-part of the second derivative at `Ũ^{(t)}` -/

section WPart

open YMFlow.Lib.Taylor

end WPart

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.HessR`
section

open scoped ENNReal Topology
open Filter Set

namespace YMFlow.Lib.Critical
variable {N : ℕ} {ε : ℝ}

section Rho

variable (K : Construction N ε) (X : Lie N)

/-- `Ã^{(1)} = s X` at a coarse link. -/
def sA (f : Link ℤ) : ℝ := if f.2 = 1 then (f.1 0 : ℝ) else 0

theorem magA1_eq_smul (f : Link ℤ) : magA1 X f = sA f • X := by
  unfold magA1 sA; split_ifs <;> simp

end Rho

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.Sites`
section

open Filter Topology

namespace YMFlow.Lib.Critical
/-- Labels on a sequence of tori and on `ℤ⁴`. -/
structure Lft (I : Type) (J : ℕ → Type) where
  /-- The projection. -/
  pr : ∀ m, I → J m
  /-- The lift. -/
  lf : ∀ m, J m → I
  pr_lf : ∀ m j, pr m (lf m j) = j
  lf_ev : ∀ i, ∀ᶠ m in atTop, lf m (pr m i) = i

namespace Lft

variable {I : Type} {J : ℕ → Type} (S : Lft I J)

theorem lf_inj (m : ℕ) : Function.Injective (S.lf m) := fun j j' h => by
  rw [← S.pr_lf m j, h, S.pr_lf]

/-- The sum over the torus as a sum over `ℤ⁴`. -/
theorem tsum_eq (m : ℕ) (F : J m → ℝ) :
    ∑' j, F j = ∑' i, (Set.range (S.lf m)).indicator (fun i => F (S.pr m i)) i := by
  classical
  have h := (S.lf_inj m).tsum_eq (f := (Set.range (S.lf m)).indicator fun i => F (S.pr m i))
    (by rw [Function.support_subset_iff']; intro x hx; exact Set.indicator_of_notMem hx _)
  rw [← h]
  refine tsum_congr fun j => ?_
  rw [Set.indicator_of_mem (Set.mem_range_self j), S.pr_lf]

theorem summable_lf {w : I → ℝ} (hw : Summable w) (m : ℕ) : Summable fun j => w (S.lf m j) :=
  hw.comp_injective (S.lf_inj m)

/-- A sum over the torus dominated through the lift. -/
theorem abs_tsum_le {w : I → ℝ} (hw : Summable w) (h0 : ∀ i, 0 ≤ w i) {m : ℕ} {F : J m → ℝ}
    (hF : ∀ j, |F j| ≤ w (S.lf m j)) : |∑' j, F j| ≤ ∑' i, w i := by
  have h := tsum_of_norm_bounded (S.summable_lf hw m).hasSum fun j => by rw [Real.norm_eq_abs]; exact hF j
  rw [Real.norm_eq_abs] at h
  exact h.trans (_root_.tsum_comp_le_tsum_of_inj hw h0 (S.lf_inj m))

/-- **The limit of a dominated sum over the tori.** -/
theorem tannery {w : I → ℝ} (hw : Summable w) (h0 : ∀ i, 0 ≤ w i) {F : ∀ m, J m → ℝ} {F' : I → ℝ}
    (hF : ∀ᶠ m in atTop, ∀ j, |F m j| ≤ w (S.lf m j))
    (hl : ∀ i, Tendsto (fun m => F m (S.pr m i)) atTop (𝓝 (F' i))) :
    Tendsto (fun m => ∑' j, F m j) atTop (𝓝 (∑' i, F' i)) := by
  classical
  simp only [S.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence hw (fun i => ?_) ?_
  · refine (hl i).congr' ?_
    filter_upwards [S.lf_ev i] with m hm
    rw [Set.indicator_of_mem (Set.mem_range.2 ⟨_, hm⟩)]
  · filter_upwards [hF] with m hm i
    by_cases hi : i ∈ Set.range (S.lf m)
    · obtain ⟨j, rfl⟩ := hi
      rw [Set.indicator_of_mem (Set.mem_range_self j), S.pr_lf, Real.norm_eq_abs]
      exact hm j
    · rw [Set.indicator_of_notMem hi, norm_zero]; exact h0 i

/-- Pairs of labels. -/
def prod {I' : Type} {J' : ℕ → Type} (S' : Lft I' J') : Lft (I × I') fun m => J m × J' m where
  pr m i := (S.pr m i.1, S'.pr m i.2)
  lf m j := (S.lf m j.1, S'.lf m j.2)
  pr_lf m j := Prod.ext (S.pr_lf m j.1) (S'.pr_lf m j.2)
  lf_ev i := by
    filter_upwards [S.lf_ev i.1, S'.lf_ev i.2] with m h h'
    exact Prod.ext h h'

end Lft

/-- Labels with a point, on the tori of sides `L m` and on `ℤ⁴`; the lift is centred. -/
structure Sys (L : ℕ → ℕ+) (I : Type) (J : ℕ → Type) extends Lft I J where
  /-- The point of a label of `ℤ⁴`. -/
  pos : I → Pt ℤ
  /-- The point of a label of the torus. -/
  posT : ∀ m, J m → Pt (Torus (L m))
  posT_pr : ∀ m i, posT m (pr m i) = proj (L m) (pos i)
  lf_pos : ∀ m j, pdist (pos (lf m j)) 0 = pdist (posT m j) 0
  sm : ∀ a : ℝ, 0 < a → Summable fun i => Real.exp (-(a * (pdist (pos i) 0 : ℝ)))

namespace Sys

variable {L : ℕ → ℕ+} {I : Type} {J : ℕ → Type} (S : Sys L I J)

/-- The distance of a label of the torus to the origin. -/
def nT (m : ℕ) (j : J m) : ℝ := (pdist (S.posT m j) 0 : ℝ)

theorem nT_nonneg (m : ℕ) (j : J m) : 0 ≤ S.nT m j := Nat.cast_nonneg _

theorem nT_lf (m : ℕ) (j : J m) : (pdist (S.pos (S.lf m j)) 0 : ℝ) = S.nT m j := by
  unfold nT; exact_mod_cast S.lf_pos m j

theorem nT_pr_le (m : ℕ) (i : I) : S.nT m (S.pr m i) ≤ pdist (S.pos i) 0 := by
  unfold nT
  rw [S.posT_pr]
  have h := YMFlow.Lib.LatticeSym.pdist_proj_le (L m) (S.pos i) 0
  have h0 : proj (L m) (0 : Pt ℤ) = 0 := by funext k; simp [proj]
  rw [h0] at h
  exact_mod_cast h

/-- The sum of `e^{-a|i|}` over the labels of `ℤ⁴`. -/
def sE (a : ℝ) : ℝ := ∑' i, Real.exp (-(a * (pdist (S.pos i) 0 : ℝ)))

theorem sE_nonneg (a : ℝ) : 0 ≤ S.sE a := tsum_nonneg fun _ => (Real.exp_pos _).le

/-- The bound of a sum over the labels of every torus. -/
theorem abs_sum_le {a : ℝ} (ha : 0 < a) (m : ℕ) (F : J m → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hF : ∀ j, |F j| ≤ D * Real.exp (-(a * S.nT m j))) : |∑' j, F j| ≤ D * S.sE a := by
  unfold sE
  rw [← tsum_mul_left]
  refine S.toLft.abs_tsum_le ((S.sm a ha).mul_left D) (fun _ => mul_nonneg hD (Real.exp_pos _).le) fun j => ?_
  rw [S.nT_lf]; exact hF j

end Sys

section Kernels

variable {L : ℕ → ℕ+} {I I' I'' : Type} {J J' J'' : ℕ → Type}

/-- The distance of two labels on the torus. -/
def dT (S : Sys L I J) (S' : Sys L I' J') (m : ℕ) (i : J m) (j : J' m) : ℝ :=
  (pdist (S.posT m i) (S'.posT m j) : ℝ)

theorem dT_nonneg (S : Sys L I J) (S' : Sys L I' J') (m : ℕ) (i : J m) (j : J' m) : 0 ≤ dT S S' m i j :=
  Nat.cast_nonneg _

theorem dT_comm (S : Sys L I J) (S' : Sys L I' J') (m : ℕ) (i : J m) (j : J' m) :
    dT S S' m i j = dT S' S m j i := by
  unfold dT
  exact_mod_cast YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps (S.posT m i) (S'.posT m j)

theorem nT_le_add (S : Sys L I J) (S' : Sys L I' J') (m : ℕ) (i : J m) (j : J' m) :
    S'.nT m j ≤ S.nT m i + dT S S' m i j := by
  unfold Sys.nT dT
  have h := YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps (S'.posT m j) (S.posT m i) 0
  have h' := YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps (S.posT m i) (S'.posT m j)
  have : pdist (S'.posT m j) 0 ≤ pdist (S.posT m i) 0 + pdist (S.posT m i) (S'.posT m j) := by omega
  exact_mod_cast this

/-- The weight of the kernels: growth `e^{Mθ(x+d)}` from the origin, decay `e^{-ad}`. -/
def wE (a θ M x d : ℝ) : ℝ := Real.exp (M * θ * (x + d) - a * d)

theorem wE_pos (a θ M x d : ℝ) : 0 < wE a θ M x d := Real.exp_pos _

/-- **The bound of a family of kernels.** -/
def Dec (S : Sys L I J) (S' : Sys L I' J') (a θ : ℝ) (M : ℝ) (t : ∀ m, ℕ → J m → J' m → ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ m in atTop, ∀ n ≤ 2, ∀ i j, |t m n i j| ≤ D * wE a θ M (S.nT m i) (dT S S' m i j)

/-- The convergence of a family of kernels to a kernel of `ℤ⁴`. -/
def Cvg (S : Sys L I J) (S' : Sys L I' J') (t : ∀ m, ℕ → J m → J' m → ℝ) (t' : ℕ → I → I' → ℝ) : Prop :=
  ∀ n ≤ 2, ∀ i j, Tendsto (fun m => t m n (S.pr m i) (S'.pr m j)) atTop (𝓝 (t' n i j))

/-- The product of two kernels, as power series. -/
def cv {A B C : Type} (t : ℕ → A → B → ℝ) (t' : ℕ → B → C → ℝ) (n : ℕ) (i : A) (k : C) : ℝ :=
  ∑' j, ∑ p ∈ Finset.antidiagonal n, t p.1 i j * t' p.2 j k

end Kernels

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.JetIns`
section

open Filter Topology

namespace YMFlow.Lib.Critical
variable {N : ℕ}

/-! ## The chain rule at the second order -/

section Chain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tc_comp_one {G : E → ℝ} {γ : ℝ → E} (hG : ContDiffAt ℝ 2 G 0) (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 = 0) :
    taylorCoeff 1 (fun s => G (γ s)) = fderiv ℝ G 0 (deriv γ 0) := by
  have h1 : HasFDerivAt G (fderiv ℝ G 0) (γ 0) := by
    rw [h0]; exact (hG.differentiableAt (by norm_num)).hasFDerivAt
  have h := h1.comp_hasDerivAt (0 : ℝ) (hγ.differentiableAt (by norm_num)).hasDerivAt
  have : taylorCoeff 1 (fun s => G (γ s)) = deriv (G ∘ γ) 0 := by
    simp [taylorCoeff, Function.comp_def]
  rw [this, h.deriv]

theorem tc_comp_two {G : E → ℝ} {γ : ℝ → E} (hG : ContDiffAt ℝ 2 G 0) (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 = 0) :
    taylorCoeff 2 (fun s => G (γ s)) =
      fderiv ℝ G 0 ((2 : ℝ)⁻¹ • deriv (deriv γ) 0) +
        fderiv ℝ (fderiv ℝ G) 0 (deriv γ 0) (deriv γ 0) / 2 := by
  have hG' : ∀ᶠ x in 𝓝 (γ 0), ContDiffAt ℝ 2 G x := by rw [h0]; exact hG.eventually (by norm_num)
  have hγ' : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 γ s := hγ.eventually (by norm_num)
  have e : deriv (fun s => G (γ s)) =ᶠ[𝓝 0] fun s => fderiv ℝ G (γ s) (deriv γ s) := by
    filter_upwards [hγ', hγ.continuousAt.eventually hG'] with s hs hs'
    exact ((hs'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (hs.differentiableAt (by norm_num)).hasDerivAt).deriv
  have h1 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) 0) (γ 0) := by
    rw [h0]
    exact ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasDerivAt (fun s => fderiv ℝ G (γ s)) (fderiv ℝ (fderiv ℝ G) 0 (deriv γ 0)) 0 :=
    h1.comp_hasDerivAt (0 : ℝ) (hγ.differentiableAt (by norm_num)).hasDerivAt
  have h3 : HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 := by
    have : ContDiffAt ℝ 1 (deriv γ) 0 := by
      have h := (hγ.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
      exact h
    exact (this.differentiableAt (by norm_num)).hasDerivAt
  have h4 := h2.clm_apply h3
  have : taylorCoeff 2 (fun s => G (γ s)) = deriv (deriv fun s => G (γ s)) 0 / 2 := by
    simp [taylorCoeff, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [this, e.deriv_eq, h4.deriv, h0, map_smul, smul_eq_mul]
  ring

end Chain

/-! ## Insertion on the labels -/

/-- The insertion of a path with the coefficients `v 1`, `v 2` into the derivatives `c` at `0`, up to the order `2`. -/
def insJ {A : Type} (c : (n : ℕ) → (Fin n → A) → ℝ) (v : ℕ → A → ℝ) : ℕ → ℝ
  | 0 => c 0 ![]
  | 1 => ∑' ℓ, c 1 ![ℓ] * v 1 ℓ
  | 2 => ∑' ℓ, c 1 ![ℓ] * v 2 ℓ + (∑' p : A × A, c 2 ![p.1, p.2] * (v 1 p.1 * v 1 p.2)) / 2
  | _ => 0

section Torus

variable {L : ℕ+}

/-- The derivatives of a function of the fields at `0` on the basis of the labels. -/
def cfT {R : Type} [DecidableEq R] (G : Field R (Lie N) → ℝ) (n : ℕ) (ℓ : Fin n → Link R × LieIdx N) : ℝ :=
  dirDeriv G 0 (fun r => (ℓ r).1) fun r => lieBasis N (ℓ r).2

/-- A coordinate of a field. -/
def crd {R : Type} (B : Field R (Lie N)) (ℓ : Link R × LieIdx N) : ℝ := inner ℝ (lieBasis N ℓ.2) (B ℓ.1)

theorem field_expand (v : Field (Torus L) (Lie N)) :
    v = ∑ ℓ : FLabT L N, crd v ℓ • atLink ℓ.1 (lieBasis N ℓ.2) := by
  classical
  rw [Fintype.sum_prod_type]
  have h : ∀ f : Link (Torus L), ∑ α, crd v (f, α) • atLink f (lieBasis N α) = atLink f (v f) := fun f => by
    have h1 := (lieBasis N).sum_repr' (v f)
    conv_rhs => rw [← h1]
    funext g
    simp only [crd, Finset.sum_apply, Pi.smul_apply, atLink]
    by_cases hg : g = f
    · subst hg; simp
    · simp [hg]
  simp only [h]
  exact (Finset.univ_sum_single v).symm

/-- The slice `t ↦ Σ_r t_r (Y_r at e_r)` as a linear map into the fields of the torus. -/
def sliceT {n : ℕ} (es : Fin n → Link (Torus L)) (Ys : Fin n → Lie N) : (Fin n → ℝ) →L[ℝ] Field (Torus L) (Lie N) :=
  ∑ r, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) r).smulRight (atLink (es r) (Ys r))

theorem sliceT_apply {n : ℕ} (es : Fin n → Link (Torus L)) (Ys : Fin n → Lie N) (t : Fin n → ℝ) :
    sliceT es Ys t = ∑ r, t r • atLink (es r) (Ys r) := by
  simp [sliceT]

theorem dirDeriv_eq_iter {G : Field (Torus L) (Lie N) → ℝ} {n : ℕ} (hG : ContDiffAt ℝ n G 0)
    (es : Fin n → Link (Torus L)) (Ys : Fin n → Lie N) :
    dirDeriv G 0 es Ys = iteratedFDeriv ℝ n G 0 fun r => atLink (es r) (Ys r) := by
  classical
  have h := YMFlow.Lib.Taylor.iteratedFDeriv_comp_affine (φ := G) (p := 0) (sliceT es Ys) (x := 0)
    (by rw [map_zero, add_zero]; exact hG)
  unfold dirDeriv
  simp only [sliceT_apply] at h
  rw [h]
  simp only [Finset.sum_const_zero, zero_smul, Pi.zero_apply, add_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext r
  rw [sliceT_apply, Finset.sum_eq_single r (fun r' _ h' => by simp [h']) (by simp)]
  simp

theorem cfT_one {G : Field (Torus L) (Lie N) → ℝ} (hG : ContDiffAt ℝ 2 G 0) (ℓ : FLabT L N) :
    cfT G 1 ![ℓ] = fderiv ℝ G 0 (atLink ℓ.1 (lieBasis N ℓ.2)) := by
  unfold cfT
  rw [dirDeriv_eq_iter (hG.of_le (by norm_num)), iteratedFDeriv_one_apply]
  simp

theorem cfT_two {G : Field (Torus L) (Lie N) → ℝ} (hG : ContDiffAt ℝ 2 G 0) (ℓ ℓ' : FLabT L N) :
    cfT G 2 ![ℓ, ℓ'] =
      fderiv ℝ (fderiv ℝ G) 0 (atLink ℓ.1 (lieBasis N ℓ.2)) (atLink ℓ'.1 (lieBasis N ℓ'.2)) := by
  unfold cfT
  rw [dirDeriv_eq_iter hG, iteratedFDeriv_two_apply]
  simp

/-- The coefficients of the coordinates of a path. -/
def crdJ {R : Type} (γ : ℝ → Field R (Lie N)) (j : ℕ) (ℓ : Link R × LieIdx N) : ℝ :=
  taylorCoeff j fun s => crd (γ s) ℓ

theorem crd_hasDerivAt {γ : ℝ → Field (Torus L) (Lie N)} {v : Field (Torus L) (Lie N)} {s : ℝ}
    (h : HasDerivAt γ v s) (ℓ : FLabT L N) : HasDerivAt (fun s => crd (γ s) ℓ) (crd v ℓ) s := by
  have h1 := (hasDerivAt_pi.1 h) ℓ.1
  have h2 := (hasDerivAt_const s (lieBasis N ℓ.2)).inner ℝ h1
  simpa [crd] using h2

theorem crdJ_one {γ : ℝ → Field (Torus L) (Lie N)} (hγ : ContDiffAt ℝ 2 γ 0) (ℓ : FLabT L N) :
    crdJ γ 1 ℓ = crd (deriv γ 0) ℓ := by
  have h := crd_hasDerivAt (hγ.differentiableAt (by norm_num)).hasDerivAt ℓ
  simp [crdJ, taylorCoeff, h.deriv]

theorem crdJ_two {γ : ℝ → Field (Torus L) (Lie N)} (hγ : ContDiffAt ℝ 2 γ 0) (ℓ : FLabT L N) :
    crdJ γ 2 ℓ = crd ((2 : ℝ)⁻¹ • deriv (deriv γ) 0) ℓ := by
  have hγ' : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 γ s := hγ.eventually (by norm_num)
  have e : deriv (fun s => crd (γ s) ℓ) =ᶠ[𝓝 0] fun s => crd (deriv γ s) ℓ := by
    filter_upwards [hγ'] with s hs
    exact (crd_hasDerivAt (hs.differentiableAt (by norm_num)).hasDerivAt ℓ).deriv
  have h3 : HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 := by
    have : ContDiffAt ℝ 1 (deriv γ) 0 :=
      (hγ.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    exact (this.differentiableAt (by norm_num)).hasDerivAt
  have h4 := crd_hasDerivAt h3 ℓ
  have : crdJ γ 2 ℓ = deriv (deriv fun s => crd (γ s) ℓ) 0 / 2 := by
    simp [crdJ, taylorCoeff, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [this, e.deriv_eq, h4.deriv]
  simp only [crd, Pi.smul_apply, inner_smul_right]
  ring

theorem lin_expand (T : Field (Torus L) (Lie N) →L[ℝ] ℝ) (u : Field (Torus L) (Lie N)) :
    T u = ∑ ℓ : FLabT L N, T (atLink ℓ.1 (lieBasis N ℓ.2)) * crd u ℓ := by
  conv_lhs => rw [field_expand u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem bilin_expand (T : Field (Torus L) (Lie N) →L[ℝ] Field (Torus L) (Lie N) →L[ℝ] ℝ)
    (u : Field (Torus L) (Lie N)) :
    T u u = ∑ p : FLabT L N × FLabT L N, T (atLink p.1.1 (lieBasis N p.1.2)) (atLink p.2.1 (lieBasis N p.2.2)) *
      (crd u p.1 * crd u p.2) := by
  rw [Fintype.sum_prod_type]
  have h1 := lin_expand (T.flip u) u
  rw [ContinuousLinearMap.flip_apply] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [ContinuousLinearMap.flip_apply, lin_expand (T _) u, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ℓ' _ => by ring

/-- **The coefficients along a path by insertion.** -/
theorem tc_ins {G : Field (Torus L) (Lie N) → ℝ} {γ : ℝ → Field (Torus L) (Lie N)} (hG : ContDiffAt ℝ 2 G 0)
    (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 = 0) {n : ℕ} (hn : n ≤ 2) :
    taylorCoeff n (fun s => G (γ s)) = insJ (cfT G) (crdJ γ) n := by
  interval_cases n
  · simp only [insJ, cfT, taylorCoeff, iteratedDeriv_zero, h0, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [dirDeriv_eq_iter (hG.of_le (by norm_num)), iteratedFDeriv_zero_apply]
  · rw [tc_comp_one hG hγ h0, insJ]
    conv_lhs => rw [field_expand (deriv γ 0)]
    rw [map_sum, tsum_fintype]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [map_smul, smul_eq_mul, cfT_one hG, crdJ_one hγ, mul_comm]
  · rw [tc_comp_two hG hγ h0, insJ]
    congr 1
    · conv_lhs => rw [field_expand ((2 : ℝ)⁻¹ • deriv (deriv γ) 0)]
      rw [map_sum, tsum_fintype]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [map_smul, smul_eq_mul, cfT_one hG, crdJ_two hγ, mul_comm]
    · congr 1
      rw [bilin_expand, tsum_fintype]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [cfT_two hG, crdJ_one hγ, crdJ_one hγ]

end Torus

/-! ## Bounds and limits of the insertion -/

section Limits

variable {L : ℕ → ℕ+} {A : Type} {B : ℕ → Type} {a θ : ℝ}

/-- A family of paths which grows slowly from the origin. -/
def UDec (S : Sys L A B) (θ M : ℝ) (v : ∀ m, ℕ → B m → ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ m in atTop, ∀ n ≤ 2, ∀ ℓ, |v m n ℓ| ≤ D * Real.exp (M * θ * S.nT m ℓ)

/-- The convergence of a family of paths. -/
def UCvg (S : Sys L A B) (v : ∀ m, ℕ → B m → ℝ) (v' : ℕ → A → ℝ) : Prop :=
  ∀ n ≤ 2, ∀ ℓ, Tendsto (fun m => v m n (S.pr m ℓ)) atTop (𝓝 (v' n ℓ))

/-- The bound of the coefficients at one anchor: `W e^{-a Σ_r δ(ℓ_r)}`, `δ` the distance to the anchor. -/
def CfB {A : Type} (c : (n : ℕ) → (Fin n → A) → ℝ) (δ : A → ℝ) (a W : ℝ) : Prop :=
  ∀ n ≤ 2, ∀ ℓ : Fin n → A, |c n ℓ| ≤ W * Real.exp (-(a * ∑ r, δ (ℓ r)))

theorem exp_ins_le {M x δ n : ℝ} (hθ : 0 ≤ θ) (hM : 0 ≤ M) (ha : (M + 1) * θ ≤ a) (hδ : 0 ≤ δ) (hn : n ≤ x + δ) :
    Real.exp (-(a * δ)) * Real.exp (M * θ * n) ≤ Real.exp ((M + 1) * θ * x) * Real.exp (-(θ * n)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 : (M + 1) * θ * n ≤ (M + 1) * θ * (x + δ) := by gcongr
  have h2 : (M + 1) * θ * δ ≤ a * δ := mul_le_mul_of_nonneg_right ha hδ
  linarith

/-- The bound of a term of the first order. -/
theorem ins_term_one {c v M x δ n W D : ℝ} (hθ : 0 ≤ θ) (hM : 0 ≤ M) (ha : (M + 1) * θ ≤ a) (hδ : 0 ≤ δ)
    (hn : n ≤ x + δ) (hc : |c| ≤ W * Real.exp (-(a * δ))) (hv : |v| ≤ D * Real.exp (M * θ * n)) (hW : 0 ≤ W)
    (hD : 0 ≤ D) : |c * v| ≤ W * D * Real.exp ((M + 1) * θ * x) * Real.exp (-(θ * n)) := by
  rw [abs_mul]
  calc |c| * |v| ≤ (W * Real.exp (-(a * δ))) * (D * Real.exp (M * θ * n)) :=
        mul_le_mul hc hv (abs_nonneg _) (mul_nonneg hW (Real.exp_pos _).le)
    _ = W * D * (Real.exp (-(a * δ)) * Real.exp (M * θ * n)) := by ring
    _ ≤ W * D * (Real.exp ((M + 1) * θ * x) * Real.exp (-(θ * n))) :=
        mul_le_mul_of_nonneg_left (exp_ins_le hθ hM ha hδ hn) (mul_nonneg hW hD)
    _ = _ := by ring

/-- The bound of a term of the second order. -/
theorem ins_term_two {c v v' M x δ δ' n n' W D : ℝ} (hθ : 0 ≤ θ) (hM : 0 ≤ M) (ha : (M + 1) * θ ≤ a) (hδ : 0 ≤ δ)
    (hδ' : 0 ≤ δ') (hn : n ≤ x + δ) (hn' : n' ≤ x + δ') (hc : |c| ≤ W * Real.exp (-(a * (δ + δ'))))
    (hv : |v| ≤ D * Real.exp (M * θ * n)) (hv' : |v'| ≤ D * Real.exp (M * θ * n')) (hW : 0 ≤ W) (hD : 0 ≤ D) :
    |c * (v * v')| ≤ W * D ^ 2 * Real.exp (2 * (M + 1) * θ * x) * (Real.exp (-(θ * n)) * Real.exp (-(θ * n'))) := by
  rw [abs_mul, abs_mul]
  have e : Real.exp (-(a * (δ + δ'))) = Real.exp (-(a * δ)) * Real.exp (-(a * δ')) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (2 * (M + 1) * θ * x) = Real.exp ((M + 1) * θ * x) * Real.exp ((M + 1) * θ * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e] at hc
  have h1 := exp_ins_le (a := a) hθ hM ha hδ hn
  have h2 := exp_ins_le (a := a) hθ hM ha hδ' hn'
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  calc |c| * (|v| * |v'|) ≤ (W * (Real.exp (-(a * δ)) * Real.exp (-(a * δ')))) *
        ((D * Real.exp (M * θ * n)) * (D * Real.exp (M * θ * n'))) :=
        mul_le_mul hc (mul_le_mul hv hv' (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = W * D ^ 2 * ((Real.exp (-(a * δ)) * Real.exp (M * θ * n)) *
        (Real.exp (-(a * δ')) * Real.exp (M * θ * n'))) := by ring
    _ ≤ W * D ^ 2 * ((Real.exp ((M + 1) * θ * x) * Real.exp (-(θ * n))) *
        (Real.exp ((M + 1) * θ * x) * Real.exp (-(θ * n')))) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by rw [e2]; ring

/-- **The bound of the insertion**, uniform in the torus and the anchor. -/
theorem abs_insJ_le (S : Sys L A B) {M : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M) (ha : (M + 1) * θ ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (c : (n : ℕ) → (Fin n → B m) → ℝ) (v : ℕ → B m → ℝ) (δ : B m → ℝ) (W D x : ℝ),
      0 ≤ W → 0 ≤ D → 0 ≤ x → (∀ ℓ, 0 ≤ δ ℓ) → (∀ ℓ, S.nT m ℓ ≤ x + δ ℓ) → CfB c δ a W →
      (∀ n ≤ 2, ∀ ℓ, |v n ℓ| ≤ D * Real.exp (M * θ * S.nT m ℓ)) → ∀ n ≤ 2,
        |insJ c v n| ≤ C * W * (1 + D) ^ 2 * Real.exp (2 * (M + 1) * θ * x) := by
  have hC := S.sE_nonneg θ
  have hs := S.abs_sum_le hθ
  set C := S.sE θ with hCdef
  refine ⟨1 + C + C ^ 2, by positivity, fun m c v δ W D x hW hD hx hδ hn hc hv n hn2 => ?_⟩
  have hx0 : 0 ≤ (M + 1) * θ * x := by positivity
  have hE : 1 ≤ Real.exp ((M + 1) * θ * x) := Real.one_le_exp hx0
  have hE2 : Real.exp ((M + 1) * θ * x) ≤ Real.exp (2 * (M + 1) * θ * x) := Real.exp_le_exp.2 (by linarith)
  have hc1 : ∀ ℓ, |c 1 ![ℓ]| ≤ W * Real.exp (-(a * δ ℓ)) := fun ℓ => by simpa using hc 1 (by norm_num) ![ℓ]
  have hc2 : ∀ ℓ ℓ', |c 2 ![ℓ, ℓ']| ≤ W * Real.exp (-(a * (δ ℓ + δ ℓ'))) := fun ℓ ℓ' => by
    simpa [Fin.sum_univ_two] using hc 2 le_rfl ![ℓ, ℓ']
  have h1 : ∀ j ≤ 2, |∑' ℓ, c 1 ![ℓ] * v j ℓ| ≤ W * D * Real.exp ((M + 1) * θ * x) * C := fun j hj =>
    hs m _ _ (by positivity) fun ℓ => ins_term_one hθ.le hM ha (hδ ℓ) (hn ℓ) (hc1 ℓ) (hv j hj ℓ) hW hD
  have hD1 : D ≤ (1 + D) ^ 2 := by nlinarith
  have hD2 : D ^ 2 ≤ (1 + D) ^ 2 := by nlinarith
  have hD3 : 1 ≤ (1 + D) ^ 2 := by nlinarith
  have h1' : ∀ j ≤ 2, |∑' ℓ, c 1 ![ℓ] * v j ℓ| ≤ C * W * (1 + D) ^ 2 * Real.exp (2 * (M + 1) * θ * x) := fun j hj =>
    (h1 j hj).trans (by
      calc W * D * Real.exp ((M + 1) * θ * x) * C = C * W * D * Real.exp ((M + 1) * θ * x) := by ring
        _ ≤ C * W * (1 + D) ^ 2 * Real.exp (2 * (M + 1) * θ * x) := by gcongr)
  set P := W * (1 + D) ^ 2 * Real.exp (2 * (M + 1) * θ * x) with hP
  have hP0 : 0 ≤ P := by positivity
  have hfin : (1 + C + C ^ 2) * W * (1 + D) ^ 2 * Real.exp (2 * (M + 1) * θ * x) = P + C * P + C ^ 2 * P := by
    rw [hP]; ring
  have h1P : ∀ j ≤ 2, |∑' ℓ, c 1 ![ℓ] * v j ℓ| ≤ C * P := fun j hj => (h1' j hj).trans (le_of_eq (by rw [hP]; ring))
  rw [hfin]
  have hCP : 0 ≤ C * P := mul_nonneg hC hP0
  have hCP2 : 0 ≤ C ^ 2 * P := mul_nonneg (sq_nonneg C) hP0
  interval_cases n
  · have h0 := hc 0 (by norm_num) ![]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
    have : W ≤ P := by
      calc W = W * 1 * 1 := by ring
        _ ≤ P := by rw [hP]; gcongr; exact hE.trans hE2
    simp only [insJ]
    linarith
  · simp only [insJ]
    linarith [h1P 1 (by norm_num)]
  · have h2 : |∑' p : B m × B m, c 2 ![p.1, p.2] * (v 1 p.1 * v 1 p.2)| ≤
        ∑' p : A × A, W * D ^ 2 * Real.exp (2 * (M + 1) * θ * x) *
          (Real.exp (-(θ * (pdist (S.pos p.1) 0 : ℝ))) * Real.exp (-(θ * (pdist (S.pos p.2) 0 : ℝ)))) := by
      refine (S.toLft.prod S.toLft).abs_tsum_le
        (((S.sm θ hθ).mul_of_nonneg (S.sm θ hθ) (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le).mul_left _)
        (fun _ => by positivity) fun p => ?_
      have h := ins_term_two (a := a) hθ.le hM ha (hδ p.1) (hδ p.2) (hn p.1) (hn p.2) (hc2 p.1 p.2)
        (hv 1 (by norm_num) p.1) (hv 1 (by norm_num) p.2) hW hD
      rw [← S.nT_lf, ← S.nT_lf] at h
      exact h
    rw [tsum_mul_left, ← (S.sm θ hθ).tsum_mul_tsum (S.sm θ hθ) ((S.sm θ hθ).mul_of_nonneg (S.sm θ hθ)
      (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le)] at h2
    have h3 : W * D ^ 2 * Real.exp (2 * (M + 1) * θ * x) * (C * C) ≤ C ^ 2 * P := by
      calc W * D ^ 2 * Real.exp (2 * (M + 1) * θ * x) * (C * C) =
            C ^ 2 * (W * D ^ 2 * Real.exp (2 * (M + 1) * θ * x)) := by ring
        _ ≤ C ^ 2 * P := by rw [hP]; gcongr
    have h4 := h2.trans h3
    have h5 := h1P 2 le_rfl
    simp only [insJ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    linarith [abs_nonneg (∑' p : B m × B m, c 2 ![p.1, p.2] * (v 1 p.1 * v 1 p.2))]

/-- **The limit of the insertion** at anchors which stay at a bounded distance `x` of the origin. -/
theorem insJ_tendsto (S : Sys L A B) {M : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M) (ha : (M + 1) * θ ≤ a)
    {c : ∀ m, (n : ℕ) → (Fin n → B m) → ℝ} {c' : (n : ℕ) → (Fin n → A) → ℝ} {v : ∀ m, ℕ → B m → ℝ}
    {v' : ℕ → A → ℝ} {δ : ∀ m, B m → ℝ} {W x : ℝ} (hW : 0 ≤ W) (hδ : ∀ m ℓ, 0 ≤ δ m ℓ)
    (hn : ∀ m ℓ, S.nT m ℓ ≤ x + δ m ℓ) (hc : ∀ᶠ m in atTop, CfB (c m) (δ m) a W) (hv : UDec S θ M v)
    (cc : ∀ n ≤ 2, ∀ ℓ : Fin n → A, Tendsto (fun m => c m n fun r => S.pr m (ℓ r)) atTop (𝓝 (c' n ℓ)))
    (cv : UCvg S v v') {n : ℕ} (hn2 : n ≤ 2) :
    Tendsto (fun m => insJ (c m) (v m) n) atTop (𝓝 (insJ c' v' n)) := by
  obtain ⟨D, hD, hv⟩ := hv
  have cc1 : ∀ ℓ : A, Tendsto (fun m => c m 1 ![S.pr m ℓ]) atTop (𝓝 (c' 1 ![ℓ])) := fun ℓ => by
    refine (cc 1 (by norm_num) ![ℓ]).congr fun m => ?_
    congr 1; funext r; fin_cases r; rfl
  have cc2 : ∀ ℓ ℓ' : A, Tendsto (fun m => c m 2 ![S.pr m ℓ, S.pr m ℓ']) atTop (𝓝 (c' 2 ![ℓ, ℓ'])) := fun ℓ ℓ' => by
    refine (cc 2 le_rfl ![ℓ, ℓ']).congr fun m => ?_
    congr 1; funext r; fin_cases r <;> rfl
  have h1 : ∀ j ≤ 2, Tendsto (fun m => ∑' ℓ, c m 1 ![ℓ] * v m j ℓ) atTop (𝓝 (∑' ℓ, c' 1 ![ℓ] * v' j ℓ)) := by
    intro j hj
    refine S.toLft.tannery (w := fun i => (W * D * Real.exp ((M + 1) * θ * x)) *
      Real.exp (-(θ * (pdist (S.pos i) 0 : ℝ)))) ((S.sm θ hθ).mul_left _) (fun _ => by positivity) ?_ fun ℓ => ?_
    · filter_upwards [hc, hv] with m hm hm' ℓ
      rw [S.nT_lf]
      exact ins_term_one hθ.le hM ha (hδ m ℓ) (hn m ℓ) (by simpa using hm 1 (by norm_num) ![ℓ]) (hm' j hj ℓ) hW hD
    · exact (cc1 ℓ).mul (cv j hj ℓ)
  interval_cases n
  · simp only [insJ]
    refine (cc 0 (by norm_num) ![]).congr fun m => ?_
    congr 1; exact Subsingleton.elim _ _
  · exact h1 1 (by norm_num)
  · simp only [insJ]
    refine (h1 2 le_rfl).add (Tendsto.div_const ?_ 2)
    refine (S.toLft.prod S.toLft).tannery (w := fun p => (W * D ^ 2 * Real.exp (2 * (M + 1) * θ * x)) *
      (Real.exp (-(θ * (pdist (S.pos p.1) 0 : ℝ))) * Real.exp (-(θ * (pdist (S.pos p.2) 0 : ℝ)))))
      (((S.sm θ hθ).mul_of_nonneg (S.sm θ hθ) (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le).mul_left _)
      (fun _ => by positivity) ?_ fun p => ?_
    · filter_upwards [hc, hv] with m hm hm' p
      have h := ins_term_two (a := a) hθ.le hM ha (hδ m p.1) (hδ m p.2) (hn m p.1) (hn m p.2)
        (by simpa [Fin.sum_univ_two] using hm 2 le_rfl ![p.1, p.2]) (hm' 1 (by norm_num) p.1) (hm' 1 (by norm_num) p.2)
        hW hD
      rw [← S.nT_lf, ← S.nT_lf] at h
      exact h
    · exact (cc2 p.1 p.2).mul ((cv 1 (by norm_num) p.1).mul (cv 1 (by norm_num) p.2))

end Limits

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.Chain`
section

open Filter Topology

namespace YMFlow.Lib.Critical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The coefficients of a path in a vector space. -/
def jetV (γ : ℝ → E) : ℕ → E
  | 0 => γ 0
  | 1 => deriv γ 0
  | 2 => (2 : ℝ)⁻¹ • deriv (deriv γ) 0
  | _ => 0

/-- The coefficients of `φ ∘ γ` from those of `γ`. -/
def chJ (φ : E → ℝ) (p : ℕ → E) : ℕ → ℝ
  | 0 => φ 0
  | 1 => iteratedFDeriv ℝ 1 φ 0 ![p 1]
  | 2 => iteratedFDeriv ℝ 1 φ 0 ![p 2] + iteratedFDeriv ℝ 2 φ 0 ![p 1, p 1] / 2
  | _ => 0

theorem tc_chJ {φ : E → ℝ} {γ : ℝ → E} (hφ : ContDiffAt ℝ 2 φ 0) (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 = 0) {n : ℕ}
    (hn : n ≤ 2) : taylorCoeff n (fun s => φ (γ s)) = chJ φ (jetV γ) n := by
  interval_cases n
  · simp [taylorCoeff, chJ, h0]
  · rw [tc_comp_one hφ hγ h0]
    simp [chJ, jetV, iteratedFDeriv_one_apply]
  · rw [tc_comp_two hφ hγ h0]
    simp [chJ, jetV, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply]

theorem abs_chJ_le {φ : E → ℝ} {p : ℕ → E} {B P : ℝ} (hB : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j φ 0‖ ≤ B) (hP : 0 ≤ P)
    (hp : ∀ j ≤ 2, 1 ≤ j → ‖p j‖ ≤ P) {n : ℕ} (hn : n ≤ 2) : |chJ φ p n| ≤ 2 * B * (1 + P) ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num))
  have h1 : ∀ j ≤ 2, 1 ≤ j → |iteratedFDeriv ℝ 1 φ 0 ![p j]| ≤ B * P := fun j hj hj' => by
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ 1 φ 0).le_opNorm _).trans ?_
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
    exact mul_le_mul (hB 1 (by norm_num)) (hp j hj hj') (norm_nonneg _) hB0
  have hBP : 0 ≤ B * P := mul_nonneg hB0 hP
  have hBP2 : 0 ≤ B * P ^ 2 := mul_nonneg hB0 (sq_nonneg P)
  have e : 2 * B * (1 + P) ^ 2 = 2 * B + 4 * (B * P) + 2 * (B * P ^ 2) := by ring
  rw [e]
  interval_cases n
  · have h0 := hB 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    simp only [chJ]; linarith
  · simp only [chJ]; linarith [h1 1 (by norm_num) le_rfl]
  · have h2 : |iteratedFDeriv ℝ 2 φ 0 ![p 1, p 1]| ≤ B * P ^ 2 := by
      rw [← Real.norm_eq_abs]
      refine ((iteratedFDeriv ℝ 2 φ 0).le_opNorm _).trans ?_
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [sq]
      have := hp 1 (by norm_num) le_rfl
      exact mul_le_mul (hB 2 le_rfl) (mul_le_mul this this (norm_nonneg _) hP) (by positivity) hB0
    simp only [chJ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    linarith [h1 2 le_rfl (by norm_num), abs_nonneg (iteratedFDeriv ℝ 2 φ 0 ![p 1, p 1])]

theorem chJ_tendsto (φ : E → ℝ) {p : ℕ → ℕ → E} {p' : ℕ → E}
    (hp : ∀ j ≤ 2, 1 ≤ j → Tendsto (fun m => p m j) atTop (𝓝 (p' j))) {n : ℕ} (hn : n ≤ 2) :
    Tendsto (fun m => chJ φ (p m) n) atTop (𝓝 (chJ φ p' n)) := by
  have h1 : ∀ j ≤ 2, 1 ≤ j → Tendsto (fun m => iteratedFDeriv ℝ 1 φ 0 ![p m j]) atTop
      (𝓝 (iteratedFDeriv ℝ 1 φ 0 ![p' j])) := fun j hj hj' => by
    refine ((iteratedFDeriv ℝ 1 φ 0).cont.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    fin_cases i
    exact hp j hj hj'
  interval_cases n
  · exact tendsto_const_nhds
  · exact h1 1 (by norm_num) le_rfl
  · refine (h1 2 le_rfl (by norm_num)).add (Tendsto.div_const ?_ 2)
    refine ((iteratedFDeriv ℝ 2 φ 0).cont.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    fin_cases i <;> exact hp 1 (by norm_num) le_rfl

theorem chJ_comp {φ : F → ℝ} (Λ : E →L[ℝ] F) (hφ : ContDiffAt ℝ 2 φ 0) (p : ℕ → E) {n : ℕ} (hn : n ≤ 2) :
    chJ (fun x => φ (Λ x)) p n = chJ φ (fun j => Λ (p j)) n := by
  have hφ' : ContDiffAt ℝ 2 φ (Λ 0) := by rw [map_zero]; exact hφ
  have e : ∀ j ≤ 2, iteratedFDeriv ℝ j (fun x => φ (Λ x)) 0 =
      (iteratedFDeriv ℝ j φ 0).compContinuousLinearMap fun _ => Λ := fun j hj => by
    have h := YMFlow.Lib.Taylor.iteratedFDeriv_comp_right_at Λ (hφ'.of_le (by exact_mod_cast hj)) le_rfl
    rw [map_zero] at h
    exact h
  have e1 : ∀ v, Λ ∘ ![v] = ![Λ v] := fun v => by funext i; fin_cases i; rfl
  have e2 : ∀ v w, Λ ∘ ![v, w] = ![Λ v, Λ w] := fun v w => by funext i; fin_cases i <;> rfl
  interval_cases n
  · simp [chJ]
  · simp only [chJ]
    rw [e 1 (by norm_num), ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact congrArg _ (e1 _)
  · simp only [chJ]
    rw [e 1 (by norm_num), e 2 le_rfl, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact congrArg₂ (fun a b : ℝ => a + b / 2) (congrArg _ (e1 _)) (congrArg _ (e2 _ _))

theorem chJ_congr {φ ψ : E → ℝ} (h : φ =ᶠ[𝓝 0] ψ) (p : ℕ → E) (n : ℕ) : chJ φ p n = chJ ψ p n := by
  match n with
  | 0 => exact h.eq_of_nhds
  | 1 => simp only [chJ]; rw [h.iteratedFDeriv ℝ 1 |>.eq_of_nhds]
  | 2 => simp only [chJ]; rw [h.iteratedFDeriv ℝ 1 |>.eq_of_nhds, h.iteratedFDeriv ℝ 2 |>.eq_of_nhds]
  | _ + 3 => exact (rfl : (0 : ℝ) = 0)

/-- **Series of functions of uniformly small arguments.** -/
theorem chJ_tsum {Q : Type} {φ : Q → E → ℝ} {δ : ℝ} (hδ : 0 < δ) {w : Q → ℝ} (hw : Summable w)
    (hφ : ∀ q x, ‖x‖ < δ → ∀ j : ℕ, j ≤ 2 → ContDiffAt ℝ j (φ q) x ∧ ‖iteratedFDeriv ℝ j (φ q) x‖ ≤ w q) (p : ℕ → E) {n : ℕ}
    (hn : n ≤ 2) : ContDiffAt ℝ 2 (fun x => ∑' q, φ q x) 0 ∧
      chJ (fun x => ∑' q, φ q x) p n = ∑' q, chJ (φ q) p n := by
  set s : Set E := Metric.ball 0 δ
  have hs : IsOpen s := Metric.isOpen_ball
  have hs' : IsPreconnected s := (convex_ball (0 : E) δ).isPreconnected
  have h0 : (0 : E) ∈ s := Metric.mem_ball_self hδ
  have hmem : ∀ x ∈ s, ‖x‖ < δ := fun x hx => by simpa [s] using hx
  have hc : ∀ q, ∀ x ∈ s, ContDiffAt ℝ (2 : ℕ) (φ q) x := fun q x hx => (hφ q x (hmem x hx) 2 le_rfl).1
  have hb : ∀ m ≤ 2, ∀ q, ∀ x ∈ s, ‖iteratedFDeriv ℝ m (φ q) x‖ ≤ w q := fun m hm q x hx => (hφ q x (hmem x hx) m hm).2
  have hD := YMFlow.Lib.Series.iteratedFDeriv_tsum_local hs hs' h0 hc (u := fun _ => w) (fun _ _ => hw) hb
  have hS : ∀ j ≤ 2, Summable fun q => iteratedFDeriv ℝ j (φ q) 0 := fun j hj =>
    Summable.of_norm_bounded hw fun q => hb j hj q 0 h0
  have hcd : ContDiffAt ℝ 2 (fun x => ∑' q, φ q x) 0 := by
    have h := YMFlow.Lib.Series.contDiffOn_tsum_local hs hs' h0 hc (u := fun _ => w) (fun _ _ => hw) hb
    exact (h.contDiffAt (hs.mem_nhds h0))
  refine ⟨hcd, ?_⟩
  have ev : ∀ j ≤ 2, ∀ v : Fin j → E, iteratedFDeriv ℝ j (fun x => ∑' q, φ q x) 0 v =
      ∑' q, iteratedFDeriv ℝ j (φ q) 0 v := fun j hj v => by
    rw [hD j hj 0 h0, ContinuousMultilinearMap.tsum_eval (hS j hj)]
  have sv : ∀ j ≤ 2, ∀ v : Fin j → E, Summable fun q => iteratedFDeriv ℝ j (φ q) 0 v := fun j hj v =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℝ v).summable (hS j hj)
  interval_cases n
  · rfl
  · exact ev 1 (by norm_num) _
  · simp only [chJ]
    rw [ev 1 (by norm_num), ev 2 le_rfl, ← tsum_div_const,
      ← (sv 1 (by norm_num) _).tsum_add ((sv 2 le_rfl _).div_const 2)]

end YMFlow.Lib.Critical

end
