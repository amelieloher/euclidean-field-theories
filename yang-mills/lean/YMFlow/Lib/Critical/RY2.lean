module

public import YMFlow.Paper.Defs.AppBGraph2
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Series.Series02
public import YMFlow.Paper.Defs.AppBGraph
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
public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Ward.RL1
public import YMFlow.Lib.Laplace.RQ12
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Critical.RY1

/-!
# YMFlow.Lib.Critical.RY2

Library subject `Critical`: shared declarations and the proof
declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.FieldEnergyS.SysG`
- `YMFlow.M3.Proofs.FieldEnergyS.GKer`
- `YMFlow.M3.Proofs.FieldEnergyS.Star`
- `YMFlow.M3.Proofs.FieldEnergyS.VertW`
- `YMFlow.M3.Proofs.FieldEnergyS.DiffD`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.FieldEnergyS.SysG`
section

open Filter Topology
open YMFlow.Lib.Torus (lft proj_lft lft_proj)

namespace YMFlow.Lib.Critical
variable {N : ℕ} {L : ℕ → ℕ+}

theorem pdist_lft {L : ℕ+} (x : Pt (Torus L)) : pdist (lft x) 0 = pdist x 0 := by
  have h := YMFlow.Lib.Torus.pdist_liftBase_zero (0 : Pt (Torus L)) x
  rw [← h]
  congr 1
  funext k
  simp [lft, YMFlow.Lib.Torus.liftBase]

theorem lft_proj_ev (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) (z : Pt ℤ) :
    ∀ᶠ m in atTop, lft (proj (L m) z) = z := by
  filter_upwards [hL.eventually_gt_atTop (2 * pdist z 0)] with m hm
  refine lft_proj z fun k => lt_of_le_of_lt ?_ hm
  have h := Finset.le_sup (f := fun i => CoordAbs.cabs (z i - (0 : Pt ℤ) i)) (Finset.mem_univ k)
  have h' : (z k).natAbs ≤ pdist z 0 := by simpa [pdist, CoordAbs.cabs] using h
  omega

/-- The field labels. -/
def fSys (N : ℕ) (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) : Sys L (FLab N) fun m => FLabT (L m) N where
  pr m i := (projLink (L m) i.1, i.2)
  lf m j := ((lft j.1.1, j.1.2), j.2)
  pr_lf m j := by simp [projLink, proj_lft]
  lf_ev i := by
    filter_upwards [lft_proj_ev hL i.1.1] with m hm
    simp [projLink, hm]
  pos i := i.1.1
  posT m j := j.1.1
  posT_pr m i := rfl
  lf_pos m j := pdist_lft _
  sm a ha := by
    have h := (summable_wl ha).mul_of_nonneg (Summable.of_finite (f := fun _ : LieIdx N => (1 : ℝ)))
      (fun _ => (Real.exp_pos _).le) fun _ => zero_le_one
    simpa [wl] using h

section TargetSys

end TargetSys

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.GKer`
section

open Filter Topology

namespace YMFlow.Lib.Critical
variable {N : ℕ} {L L' : ℕ → ℕ+}

section Insertion

variable {I I' A : Type} {J J' B : ℕ → Type} {a θ M : ℝ}

/-- The insertion of a path into a family of kernels: the bound. -/
theorem ins_Dec (S : Sys L I J) (S' : Sys L I' J') (SB : Sys L' A B) (hθ : 0 < θ) (hM : 0 ≤ M)
    (ha : (M + 1) * θ ≤ a) {cf : ∀ m, (n : ℕ) → (Fin n → B m) → J m → J' m → ℝ} {v : ∀ m, ℕ → B m → ℝ}
    (δ : ∀ m, J m → B m → ℝ) (hδ : ∀ m i ℓ, 0 ≤ δ m i ℓ) (hn : ∀ m i ℓ, SB.nT m ℓ ≤ S.nT m i + δ m i ℓ)
    {C : ℝ} (hC : 0 ≤ C) (hcf : ∀ᶠ m in atTop, ∀ i j,
      CfB (fun n ℓ => cf m n ℓ i j) (δ m i) a (C * Real.exp (-(a * dT S S' m i j))))
    (hv : UDec SB θ M v) :
    Dec S S' a θ (2 * (M + 1)) fun m n i j => insJ (fun n ℓ => cf m n ℓ i j) (v m) n := by
  obtain ⟨E, hE, h⟩ := abs_insJ_le SB hθ hM ha
  obtain ⟨D, hD, hv⟩ := hv
  refine ⟨E * C * (1 + D) ^ 2, by positivity, ?_⟩
  filter_upwards [hcf, hv] with m hm hm' n hn2 i j
  refine (h m _ (v m) (δ m i) _ D (S.nT m i) (mul_nonneg hC (Real.exp_pos _).le) hD (S.nT_nonneg m i) (hδ m i)
    (hn m i) (hm i j) hm' n hn2).trans ?_
  have h1 : 0 ≤ 2 * (M + 1) * θ * dT S S' m i j := mul_nonneg (by positivity) (dT_nonneg _ _ _ _ _)
  have h2 : Real.exp (-(a * dT S S' m i j)) * Real.exp (2 * (M + 1) * θ * S.nT m i) ≤
      wE a θ (2 * (M + 1)) (S.nT m i) (dT S S' m i j) := by
    unfold wE
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  calc E * (C * Real.exp (-(a * dT S S' m i j))) * (1 + D) ^ 2 * Real.exp (2 * (M + 1) * θ * S.nT m i)
      = E * C * (1 + D) ^ 2 * (Real.exp (-(a * dT S S' m i j)) * Real.exp (2 * (M + 1) * θ * S.nT m i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The insertion of a path into a family of kernels: the limit. -/
theorem ins_Cvg (S : Sys L I J) (S' : Sys L I' J') (SB : Sys L' A B) (ha0 : 0 ≤ a) (hθ : 0 < θ) (hM : 0 ≤ M)
    (ha : (M + 1) * θ ≤ a) {cf : ∀ m, (n : ℕ) → (Fin n → B m) → J m → J' m → ℝ} {v : ∀ m, ℕ → B m → ℝ}
    {cf' : (n : ℕ) → (Fin n → A) → I → I' → ℝ} {v' : ℕ → A → ℝ}
    (δ : ∀ m, J m → B m → ℝ) (hδ : ∀ m i ℓ, 0 ≤ δ m i ℓ) (hn : ∀ m i ℓ, SB.nT m ℓ ≤ S.nT m i + δ m i ℓ)
    {C : ℝ} (hC : 0 ≤ C) (hcf : ∀ᶠ m in atTop, ∀ i j,
      CfB (fun n ℓ => cf m n ℓ i j) (δ m i) a (C * Real.exp (-(a * dT S S' m i j))))
    (hv : UDec SB θ M v) (cv : UCvg SB v v')
    (cc : ∀ n ≤ 2, ∀ (ℓ : Fin n → A) i j,
      Tendsto (fun m => cf m n (fun r => SB.pr m (ℓ r)) (S.pr m i) (S'.pr m j)) atTop (𝓝 (cf' n ℓ i j))) :
    Cvg S S' (fun m n i j => insJ (fun n ℓ => cf m n ℓ i j) (v m) n)
      fun n i j => insJ (fun n ℓ => cf' n ℓ i j) v' n := by
  intro n hn2 i j
  refine insJ_tendsto SB (δ := fun m => δ m (S.pr m i)) (x := (pdist (S.pos i) 0 : ℝ)) (W := C) (M := M) hθ hM ha hC
    (fun m => hδ m _) (fun m ℓ => (hn m (S.pr m i) ℓ).trans (by have := S.nT_pr_le m i; linarith)) ?_ hv
    (fun n hn ℓ => cc n hn ℓ i j) cv hn2
  filter_upwards [hcf] with m hm n hn ℓ
  refine (hm (S.pr m i) (S'.pr m j) n hn ℓ).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  refine mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 ?_)
  have := mul_nonneg ha0 (dT_nonneg S S' m (S.pr m i) (S'.pr m j))
  linarith

end Insertion

/-! ## The diameter of the labels -/

/-! ## A gauge condition on a sequence of tori -/

section Gauge

variable {T : Type} {TT : ℕ+ → Type}

variable {b : ℕ} {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}

/-- The constant of the orders `0, 1, 2`. -/
def C3 (C : ℕ → ℝ) : ℝ := |C 0| + |C 1| + |C 2|

theorem C3_nonneg (C : ℕ → ℝ) : 0 ≤ C3 C := by unfold C3; positivity

theorem le_C3 (C : ℕ → ℝ) {n : ℕ} (hn : n ≤ 2) : C n ≤ C3 C := by
  unfold C3
  have h0 := abs_nonneg (C 0); have h1 := abs_nonneg (C 1); have h2 := abs_nonneg (C 2)
  interval_cases n
  · linarith [le_abs_self (C 0)]
  · linarith [le_abs_self (C 1)]
  · linarith [le_abs_self (C 2)]

end Gauge

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.Star`
section

open Filter Topology

namespace YMFlow.Lib.Critical
variable {N : ℕ} {L : ℕ → ℕ+}

/-- The points of the tori. -/
def pSys (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) : Sys L (Pt ℤ) fun m => Pt (Torus (L m)) where
  pr m i := proj (L m) i
  lf _ j := YMFlow.Lib.Torus.lft j
  pr_lf _ j := YMFlow.Lib.Torus.proj_lft j
  lf_ev i := lft_proj_ev hL i
  pos i := i
  posT _ j := j
  posT_pr _ _ := rfl
  lf_pos _ _ := pdist_lft _
  sm _ ha := YMFlow.Lib.Ward.summable_exp_pdist ha 0

/-- The sum over the points of a torus of the exponential of the distance to a point. -/
theorem sum_exp_dist_le (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) {κ : ℝ} (hκ : 0 < κ) (m : ℕ)
    (y : Pt (Torus (L m))) : ∑ x, Real.exp (-(κ * (pdist x y : ℝ))) ≤ (pSys hL).sE κ := by
  have h1 : ∑ x, Real.exp (-(κ * (pdist x y : ℝ))) = ∑ x, Real.exp (-(κ * (pdist x (0 : Pt (Torus (L m))) : ℝ))) := by
    rw [← Equiv.sum_comp (Equiv.addRight y) fun x => Real.exp (-(κ * (pdist x y : ℝ)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : pdist (x + y) y = pdist x 0 := by unfold pdist; simp
    show Real.exp (-(κ * (pdist (x + y) y : ℝ))) = _
    rw [this]
  have h2 := (pSys hL).abs_sum_le hκ m (fun x => Real.exp (-(κ * (pdist x (0 : Pt (Torus (L m))) : ℝ)))) 1 zero_le_one
    fun j => by rw [one_mul, abs_of_pos (Real.exp_pos _)]; exact le_rfl
  rw [one_mul, tsum_fintype] at h2
  rw [h1]
  exact (le_abs_self _).trans h2

/-- The total distance of the labels of a vertex. -/
def vlT {L : ℕ+} {d : ℕ} (is : Fin d → FLabT L N) : ℝ := ∑ r, ∑ r', (pdist (is r).1.1 (is r').1.1 : ℝ)

/-- The total distance of the labels of a vertex to the origin. -/
def vpT {L : ℕ+} {d : ℕ} (is : Fin d → FLabT L N) : ℝ := ∑ r, (pdist (is r).1.1 0 : ℝ)

/-- **The bounds of the vertices on the tori.** -/
def VBT {d : ℕ} (μ κ : ℝ) (V : ∀ m, (Fin d → FLabT (L m) N) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ is, |V m is| ≤ C * Real.exp (μ * vpT is) * Real.exp (-(κ * vlT is))

/-- The distance of the centre to the labels. -/
def cdT {L : ℕ+} {d : ℕ} (x : Pt (Torus L)) (is : Fin d → FLabT L N) : ℝ := ∑ r, (pdist x (is r).1.1 : ℝ)

theorem cdT_nonneg {L : ℕ+} {d : ℕ} (x : Pt (Torus L)) (is : Fin d → FLabT L N) : 0 ≤ cdT x is :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem le_cdT {L : ℕ+} {d : ℕ} (x : Pt (Torus L)) (is : Fin d → FLabT L N) (r : Fin d) :
    (pdist x (is r).1.1 : ℝ) ≤ cdT x is :=
  Finset.single_le_sum (f := fun r => (pdist x (is r).1.1 : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ r)

theorem vlT_le_cdT {L : ℕ+} {d : ℕ} (x : Pt (Torus L)) (is : Fin d → FLabT L N) : vlT is ≤ 2 * d * cdT x is := by
  have h : ∀ r r', (pdist (is r).1.1 (is r').1.1 : ℝ) ≤ (pdist x (is r).1.1 : ℝ) + pdist x (is r').1.1 := fun r r' => by
    have h1 := YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps (is r).1.1 x (is r').1.1
    have h2 := YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps x (is r).1.1
    exact_mod_cast (by omega : pdist (is r).1.1 (is r').1.1 ≤ pdist x (is r).1.1 + pdist x (is r').1.1)
  unfold vlT
  calc _ ≤ ∑ r, ∑ r', ((pdist x (is r).1.1 : ℝ) + pdist x (is r').1.1) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => h r r'
    _ = 2 * d * cdT x is := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cdT]
        rw [← Finset.mul_sum]; ring

theorem abs_center_le {L : ℕ+} {d : ℕ} (x : Pt (Torus L)) (is : Fin d → FLabT L N) (r : Fin d) :
    (pdist x 0 : ℝ) ≤ (pdist (is r).1.1 0 : ℝ) + pdist x (is r).1.1 := by
  have h1 := YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps x (is r).1.1 0
  exact_mod_cast (by omega : pdist x 0 ≤ pdist (is r).1.1 0 + pdist x (is r).1.1)

theorem abs_label_le {L : ℕ+} {d : ℕ} (x : Pt (Torus L)) (is : Fin d → FLabT L N) (r : Fin d) :
    (pdist x 0 : ℝ) ≤ (pdist (is r).1.1 0 : ℝ) + cdT x is := (abs_center_le x is r).trans (by linarith [le_cdT x is r])

section Star

variable {Q : Type} {d : ℕ}

/-- **The bounds of the terms of a vertex with a centre.** -/
def StarB (μ κ : ℝ) (h : Q → ℝ) (F : ∀ m, (Fin d → FLabT (L m) N) → Pt (Torus (L m)) → Q → ℝ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ m in atTop, ∀ is x σ,
    |F m is x σ| ≤ E * h σ * (Real.exp (μ * (pdist x 0 : ℝ)) * Real.exp (-(κ * cdT x is)))

/-- The vertex. -/
def starV (F : ∀ m, (Fin d → FLabT (L m) N) → Pt (Torus (L m)) → Q → ℝ) (m : ℕ) (is : Fin d → FLabT (L m) N) : ℝ :=
  ∑ x, ∑' σ, F m is x σ

variable {μ κ : ℝ} {h : Q → ℝ} {F : ∀ m, (Fin d → FLabT (L m) N) → Pt (Torus (L m)) → Q → ℝ}

/-- One centre. -/
theorem star_inner (hs : Summable h) {F : Q → ℝ} {E w : ℝ} (hF : ∀ σ, |F σ| ≤ E * h σ * w) :
    |∑' σ, F σ| ≤ E * (∑' σ, h σ) * w := by
  have h1 := tsum_of_norm_bounded ((hs.hasSum.mul_left E).mul_right w) fun σ => by rw [Real.norm_eq_abs]; exact hF σ
  rwa [Real.norm_eq_abs] at h1

/-- **The bound of a vertex with a centre.** -/
theorem StarB.vb (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) (hF : StarB μ κ h F) (hd : 0 < d) (hs : Summable h)
    (h0 : ∀ σ, 0 ≤ h σ) (hμ : 0 ≤ μ) (hκ : 4 * μ < κ) : VBT μ (κ / (4 * d)) (starV F) := by
  obtain ⟨E, hE, hF⟩ := hF
  have hκ0 : 0 < κ := by linarith
  have hH : 0 ≤ ∑' σ, h σ := tsum_nonneg h0
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨E * (∑' σ, h σ) * (pSys hL).sE (κ / 4), mul_nonneg (mul_nonneg hE hH) ((pSys hL).sE_nonneg _), ?_⟩
  filter_upwards [hF] with m hm is
  set r₀ : Fin d := ⟨0, hd⟩
  have hx : ∀ x, |∑' σ, F m is x σ| ≤ E * (∑' σ, h σ) * (Real.exp (μ * vpT is) * Real.exp (-(κ / (4 * d) * vlT is))) *
      Real.exp (-(κ / 4 * (pdist x (is r₀).1.1 : ℝ))) := fun x => by
    refine (star_inner hs (hm is x)).trans ?_
    rw [mul_assoc (E * _)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hE hH)
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h1 := abs_label_le x is r₀
    have h2 : (pdist (is r₀).1.1 0 : ℝ) ≤ vpT is :=
      Finset.single_le_sum (f := fun r => (pdist (is r).1.1 0 : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ r₀)
    have h3 : κ / (4 * d) * vlT is ≤ κ / 2 * cdT x is := by
      calc κ / (4 * d) * vlT is ≤ κ / (4 * d) * (2 * d * cdT x is) :=
            mul_le_mul_of_nonneg_left (vlT_le_cdT x is) (by positivity)
        _ = κ / 2 * cdT x is := by field_simp; ring
    have h4 := mul_le_mul_of_nonneg_left (le_cdT x is r₀) (by positivity : 0 ≤ κ / 4)
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _)) hμ
    have h6 := mul_le_mul_of_nonneg_right hκ.le (cdT_nonneg x is)
    linarith
  unfold starV
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => hx x).trans ?_)
  rw [← Finset.mul_sum]
  have h7 := sum_exp_dist_le hL (by positivity : 0 < κ / 4) m (is r₀).1.1
  refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq (by ring))

/-- The sum over the centres and the indices as one series. -/
theorem star_tsum (hs : Summable h) {m : ℕ} {is : Fin d → FLabT (L m) N} {E : ℝ} {w : Pt (Torus (L m)) → ℝ}
    (hF : ∀ x σ, |F m is x σ| ≤ E * h σ * w x) : starV F m is = ∑' q : Pt (Torus (L m)) × Q, F m is q.1 q.2 := by
  have h1 : ∀ x, Summable fun σ => F m is x σ := fun x =>
    Summable.of_norm_bounded ((hs.mul_left E).mul_right (w x)) fun σ => by rw [Real.norm_eq_abs]; exact hF x σ
  have h2 : Summable fun q : Pt (Torus (L m)) × Q => F m is q.1 q.2 := by
    have h3 : Summable fun q : Pt (Torus (L m)) × Q => |F m is q.1 q.2| := by
      rw [summable_prod_of_nonneg fun _ => abs_nonneg _]
      exact ⟨fun x => (h1 x).abs, Summable.of_finite⟩
    exact h3.of_abs
  rw [h2.tsum_prod' h1, tsum_fintype]
  rfl

/-- The lift of the pairs of a centre and an index. -/
def qLft (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) (Q : Type) :
    Lft (Pt ℤ × Q) fun m => Pt (Torus (L m)) × Q :=
  (pSys hL).toLft.prod ⟨fun _ i => i, fun _ i => i, fun _ _ => rfl, fun _ => Eventually.of_forall fun _ => rfl⟩

/-- **The limit of a vertex with a centre.** -/
theorem StarB.tendsto (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) (hF : StarB μ κ h F) (hd : 0 < d) (hs : Summable h)
    (h0 : ∀ σ, 0 ≤ h σ) (hμ : 0 ≤ μ) (hκ : 4 * μ < κ) (is : Fin d → FLab N) {F' : Pt ℤ → Q → ℝ}
    (hl : ∀ x σ, Tendsto (fun m => F m (fun r => (fSys N hL).pr m (is r)) (proj (L m) x) σ) atTop (𝓝 (F' x σ))) :
    Tendsto (fun m => starV F m fun r => (fSys N hL).pr m (is r)) atTop (𝓝 (∑' q : Pt ℤ × Q, F' q.1 q.2)) := by
  obtain ⟨E, hE, hF⟩ := hF
  have hκ0 : 0 < κ := by linarith
  set r₀ : Fin d := ⟨0, hd⟩
  set e₀ : ℝ := (pdist (is r₀).1.1 0 : ℝ)
  have hb : ∀ᶠ m in atTop, ∀ x σ, |F m (fun r => (fSys N hL).pr m (is r)) x σ| ≤
      E * h σ * (Real.exp (κ * e₀) * Real.exp (-(κ / 2 * (pdist x 0 : ℝ)))) := by
    filter_upwards [hF] with m hm x σ
    refine (hm _ x σ).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hE (h0 σ)))
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h1 := abs_label_le x (fun r => (fSys N hL).pr m (is r)) r₀
    have h2 : (pdist ((fSys N hL).pr m (is r₀)).1.1 0 : ℝ) ≤ e₀ := (fSys N hL).nT_pr_le m (is r₀)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _)) hκ0.le
    have h4 : 0 ≤ (κ / 2 - μ) * (pdist x 0 : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  have hw : Summable fun q : Pt ℤ × Q => (E * Real.exp (κ * e₀)) * (Real.exp (-(κ / 2 * (pdist q.1 0 : ℝ))) * h q.2) :=
    (((YMFlow.Lib.Ward.summable_exp_pdist (by positivity : 0 < κ / 2) 0)).mul_of_nonneg hs
      (fun _ => (Real.exp_pos _).le) h0).mul_left _
  have ht := (qLft hL Q).tannery hw (fun q => mul_nonneg (mul_nonneg hE (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le (h0 _)))
    (F := fun m q => F m (fun r => (fSys N hL).pr m (is r)) q.1 q.2) (F' := fun q => F' q.1 q.2) (by
      filter_upwards [hb] with m hm q
      refine (hm q.1 q.2).trans (le_of_eq ?_)
      have : pdist ((qLft hL Q).lf m q).1 0 = pdist q.1 0 := pdist_lft q.1
      rw [this]
      show _ = _ * (_ * h q.2)
      ring) fun q => hl q.1 q.2
  refine ht.congr' ?_
  filter_upwards [hb] with m hm
  exact (star_tsum hs hm).symm

end Star

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.VertW`
section

open scoped ENNReal Topology
open Filter Set

namespace YMFlow.Lib.Critical
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

open YMFlow.Lib.Taylor

/-- The directions `(rv e_r Y_r, 0)` in the chart of `S + p`. -/
def βd (S : Finset (Link ℤ)) (p : Pt ℤ) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) :
    Fin d → (S → Lie N) × (S → Lie N) :=
  fun r => (rv S p (es r) (Ys r), 0)

theorem norm_βd_le (S : Finset (Link ℤ)) (p : Pt ℤ) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (r : Fin d) :
    ‖βd S p es Ys r‖ ≤ ‖Ys r‖ := by
  unfold βd
  rw [Prod.norm_def, norm_zero]
  exact max_le (norm_rv_le _ _ _ _) (norm_nonneg _)

theorem prod_norm_βd_le (S : Finset (Link ℤ)) (p : Pt ℤ) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) :
    ∏ r, ‖βd S p es Ys r‖ ≤ ∏ r, ‖Ys r‖ :=
  Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => norm_βd_le S p es Ys r

theorem prod_norm_βd_eq_zero (S : Finset (Link ℤ)) (p : Pt ℤ) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N)
    {r : Fin d} (hr : (((es r).1 - p, (es r).2) : Link ℤ) ∉ S) : ∏ r, ‖βd S p es Ys r‖ = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  show ‖((rv S p (es r) (Ys r), (0 : S → Lie N)) : (S → Lie N) × (S → Lie N))‖ = 0
  rw [rv_eq_zero S p (es r) (Ys r) hr, Prod.norm_def, norm_zero, max_self]

/-- **The derivatives of a term at `exp(a) U₁` in the chart.** -/
theorem dterm_eq_phiT (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (hd : DependsOn f (S : Set (Link ℤ)))
    (p : Pt ℤ) (a : Field ℤ (Lie N)) (U₁ : Field ℤ (SU N)) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N)
    (hD : ContDiffAt ℝ d (Gc f S (translate p U₁)) (0, rB S p a)) :
    dirDeriv (fun A => f (translate p (expMul A (expMul a U₁)))) 0 es Ys =
      phiT f S (translate p U₁) (βd S p es Ys) (rB S p a) := by
  set G := Gc f S (translate p U₁)
  set v := rB S p a
  set r : Fin d → (S → Lie N) := fun i => rv S p (es i) (Ys i)
  set L : (Fin d → ℝ) →L[ℝ] (S → Lie N) × (S → Lie N) :=
    (ContinuousLinearMap.inl ℝ (S → Lie N) (S → Lie N)).comp (sliceL r)
  have hf : (fun τ : Fin d → ℝ => f (translate p (expMul ((0 : Field ℤ (Lie N)) +
      ∑ i, τ i • atLink (es i) (Ys i)) (expMul a U₁)))) = fun τ => G (((0 : S → Lie N), v) + L τ) := by
    funext τ
    rw [translate_expMul f S hd]
    congr 1
    refine Prod.ext ?_ ?_
    · funext l
      simp only [L, r, ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
        Prod.fst_add, zero_add, sliceL_apply, rB, Finset.sum_apply, Pi.smul_apply,
        Pi.add_apply, Pi.zero_apply]
      rfl
    · simp [L, v]
  have hD' : ContDiffAt ℝ d G (((0 : S → Lie N), v) + L 0) := by rw [map_zero, add_zero]; exact hD
  unfold dirDeriv
  rw [hf, iteratedFDeriv_comp_affine L hD', map_zero, add_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold phiT
  congr 1
  funext i
  simp [L, βd, sliceL_single, r]

/-! ## The weights of the terms with all links in `S + x` -/

/-- `(1 + d(S))^m ‖a_S‖_{C^k}` on the terms with every `e_r - x ∈ S`. -/
def wtd (W : LocalTerms N c Cj) (k m : ℕ) {d : ℕ} (es : Fin d → Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  if ∀ r, (((es r).1 - q.1, (es r).2) : Link ℤ) ∈ q.2 then
    (1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal else 0

theorem wtd_nonneg (W : LocalTerms N c Cj) (k m : ℕ) {d : ℕ} (es : Fin d → Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) :
    0 ≤ wtd W k m es q := by
  unfold wtd; split_ifs <;> positivity

/-- The total length of a tuple of links. -/
def vlE {d : ℕ} (es : Fin d → Link ℤ) : ℝ := ∑ r, ∑ r', (pdist (es r).1 (es r').1 : ℝ)

theorem wtd_le (W : LocalTerms N c Cj) (k m : ℕ) {d : ℕ} (es : Fin d → Link ℤ) (r₀ : Fin d)
    (q : Pt ℤ × Finset (Link ℤ)) :
    wtd W k m es q ≤ Real.exp (-(c / (2 * (d : ℝ) ^ 2) * vlE es)) * hQg W m k (es r₀) q := by
  have hc := W.c_pos
  unfold wtd hQg
  by_cases h : ∀ r, (((es r).1 - q.1, (es r).2) : Link ℤ) ∈ q.2
  · rw [if_pos h, if_pos (h r₀)]
    have hpair : ∀ r r', (pdist (es r).1 (es r').1 : ℝ) ≤ dOrigin q.2 := by
      intro r r'
      have hd := YMFlow.Lib.Taylor.pdist_le_dOrigin_CovOps (h r) (h r')
      have he : pdist (es r).1 (es r').1 = pdist ((es r).1 - q.1) ((es r').1 - q.1) := by
        simp only [sub_eq_add_neg]; rw [YMFlow.Lib.Series.pdist_add_right]
      rw [← he] at hd
      exact_mod_cast hd
    have hv : vlE es ≤ (d : ℝ) ^ 2 * dOrigin q.2 := by
      unfold vlE
      calc ∑ r, ∑ r', (pdist (es r).1 (es r').1 : ℝ) ≤ ∑ _r : Fin d, ∑ _r' : Fin d, (dOrigin q.2 : ℝ) :=
            Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => hpair r r'
        _ = (d : ℝ) ^ 2 * dOrigin q.2 := by simp [Finset.sum_const, Finset.card_univ]; ring
    have hd0 : (0 : ℝ) < d := by
      have := r₀.pos; exact_mod_cast this
    have hle : c / (2 * (d : ℝ) ^ 2) * vlE es ≤ c / 2 * dOrigin q.2 := by
      have h2 : (0 : ℝ) < 2 * (d : ℝ) ^ 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ h2]
      have : c * vlE es ≤ c * ((d : ℝ) ^ 2 * dOrigin q.2) := mul_le_mul_of_nonneg_left hv hc.le
      nlinarith
    have h1 : 1 ≤ Real.exp (-(c / (2 * (d : ℝ) ^ 2) * vlE es)) * Real.exp (c / 2 * dOrigin q.2) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    unfold hWg
    have hN : 0 ≤ (1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal := by positivity
    calc (1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal
        ≤ (Real.exp (-(c / (2 * (d : ℝ) ^ 2) * vlE es)) * Real.exp (c / 2 * dOrigin q.2)) *
          ((1 + (dOrigin q.2 : ℝ)) ^ m * (cNorm (W.a q.2) q.2 k).toReal) := le_mul_of_one_le_left hN h1
      _ = _ := by ring
  · rw [if_neg h]
    exact mul_nonneg (Real.exp_pos _).le (by split_ifs <;> [exact hWg_nonneg W m k _; exact le_rfl])

theorem wtd_sum (W : LocalTerms N c Cj) (k m : ℕ) {d : ℕ} (es : Fin d → Link ℤ) (r₀ : Fin d) :
    Summable (wtd W k m es) ∧
      ∑' q, wtd W k m es q ≤ MWg W m k * Real.exp (-(c / (2 * (d : ℝ) ^ 2) * vlE es)) := by
  obtain ⟨hs, hle⟩ := hQg_sum W m k (es r₀)
  have hs' := hs.mul_left (Real.exp (-(c / (2 * (d : ℝ) ^ 2) * vlE es)))
  have hw : Summable (wtd W k m es) :=
    Summable.of_nonneg_of_le (wtd_nonneg W k m es) (wtd_le W k m es r₀) hs'
  refine ⟨hw, ?_⟩
  calc ∑' q, wtd W k m es q ≤ ∑' q, Real.exp (-(c / (2 * (d : ℝ) ^ 2) * vlE es)) * hQg W m k (es r₀) q :=
        hw.tsum_le_tsum (wtd_le W k m es r₀) hs'
    _ = Real.exp (-(c / (2 * (d : ℝ) ^ 2) * vlE es)) * ∑' q, hQg W m k (es r₀) q := tsum_mul_left
    _ ≤ Real.exp (-(c / (2 * (d : ℝ) ^ 2) * vlE es)) * MWg W m k := by gcongr
    _ = _ := by ring

/-! ## The coefficients of the W-vertices -/

section WVert

variable {ε : ℝ}

/-- The arithmetic of one term. -/
theorem dterm_arith {C x cn P P' D w e : ℝ} {m i : ℕ} (hC : 0 ≤ C) (hx : 0 ≤ x) (hcn : 0 ≤ cn) (hP' : 0 ≤ P')
    (hw0 : 0 ≤ w) (hD : D ≤ C * ((1 + x) ^ (4 * m) * cn) * P') (hP : P' ≤ P) (hw : w ≤ (3 * e + 3) * (1 + x)) :
    D * w ^ i ≤ C * P * (3 * e + 3) ^ i * ((1 + x) ^ (4 * m + i) * cn) := by
  have hA0 : 0 ≤ C * ((1 + x) ^ (4 * m) * cn) := by positivity
  have h1 := hD.trans (mul_le_mul_of_nonneg_left hP hA0)
  have h2 := mul_le_mul h1 (pow_le_pow_left₀ hw0 hw i) (pow_nonneg hw0 i) (mul_nonneg hA0 (hP'.trans hP))
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, pow_add]; ring

/-- Near every `t₀` a term along `t ↦ Ũ^{(t)}` is `phiT` along a line. -/
theorem dterm_line (K : Construction N ε) (X : Lie N) (W : LocalTerms N c Cj) (d : ℕ) {δ' : ℝ} (hδ' : 0 < δ')
    (hJ : ∀ (S : Finset (Link ℤ)) (f : Field ℤ (SU N) → ℝ), DependsOn f (S : Set (Link ℤ)) →
      IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S → ∀ (U₀ : Field ℤ (SU N)) (a₀ : S → Lie N), ‖a₀‖ < δ' →
        ContDiffAt ℝ d (Gc f S U₀) (0, a₀))
    (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (q : Pt ℤ × Finset (Link ℤ)) (t₀ : ℝ) :
    (fun t => dirDeriv (fun A => W.a q.2 (translate q.1 (expMul A (magTilde K.b X t)))) 0 es Ys) =ᶠ[𝓝 t₀]
      fun t => phiT (W.a q.2) q.2 (translate q.1 (magTilde K.b X t₀)) (βd q.2 q.1 es Ys)
        ((t - t₀) • rB q.2 q.1 (aT K.b X)) := by
  have hcn : Continuous fun t : ℝ => ‖(t - t₀) • rB q.2 q.1 (aT K.b X)‖ := by fun_prop
  have hc : Tendsto (fun t : ℝ => ‖(t - t₀) • rB q.2 q.1 (aT K.b X)‖) (𝓝 t₀) (𝓝 0) := by
    simpa using hcn.tendsto t₀
  filter_upwards [hc.eventually (gt_mem_nhds hδ')] with t ht
  have hD := hJ q.2 (W.a q.2) (W.dep q.2) (W.smooth q.2) (translate q.1 (magTilde K.b X t₀))
    (rB q.2 q.1 ((t - t₀) • aT K.b X)) (by rw [rB_smul]; exact ht)
  rw [magTilde_shift K.b X t t₀, dterm_eq_phiT _ _ (W.dep q.2) _ _ _ _ _ hD, rB_smul]

/-- The bounds of the terms, the hypothesis of the next lemmas. -/
def WTB (W : LocalTerms N c Cj) (d n : ℕ) (δ C : ℝ) : Prop :=
  ∀ (S : Finset (Link ℤ)) (U₀ : Field ℤ (SU N))
    (β : Fin d → (S → Lie N) × (S → Lie N)) (v₀ : S → Lie N), ‖v₀‖ < δ → ∀ j ≤ n,
      ContDiffAt ℝ j (phiT (W.a S) S U₀ β) v₀ ∧
      ‖iteratedFDeriv ℝ j (phiT (W.a S) S U₀ β) v₀‖ ≤
        C * ((1 + (dOrigin S : ℝ)) ^ (4 * (d + n)) * (cNorm (W.a S) S (d + n)).toReal) * ∏ i, ‖β i‖

/-- The smoothness of the charts of the terms. -/
def WJ (N d : ℕ) (δ' : ℝ) : Prop :=
  ∀ (S : Finset (Link ℤ)) (f : Field ℤ (SU N) → ℝ), DependsOn f (S : Set (Link ℤ)) →
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S → ∀ (U₀ : Field ℤ (SU N)) (a₀ : S → Lie N), ‖a₀‖ < δ' →
      ContDiffAt ℝ d (Gc f S U₀) (0, a₀)

/-- The terms are smooth along `t ↦ Ũ^{(t)}`. -/
theorem dterm_contDiff (K : Construction N ε) (X : Lie N) (W : LocalTerms N c Cj) (d n : ℕ)
    {δ C δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (hW : WTB W d n δ C) (hJ : WJ N d δ') (es : Fin d → Link ℤ)
    (Ys : Fin d → Lie N) (q : Pt ℤ × Finset (Link ℤ)) (t₀ : ℝ) :
    ContDiffAt ℝ n
      (fun t => dirDeriv (fun A => W.a q.2 (translate q.1 (expMul A (magTilde K.b X t)))) 0 es Ys) t₀ :=
  (contDiffAt_line (hW q.2 _ _ 0 (by rw [norm_zero]; exact hδ) n le_rfl).1 _ t₀).congr_of_eventuallyEq
    (dterm_line K X W d hδ' hJ es Ys q t₀)

/-- The derivatives of all orders `i ≤ n` of one term along `t ↦ Ũ^{(t)}`, at every `t₀`. -/
theorem dterm_deriv_le (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) (W : LocalTerms N c Cj) (d n : ℕ)
    {δ C δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (hW : WTB W d n δ C) (hJ : WJ N d δ')
    (hC : 0 ≤ C) (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (r₀ : Fin d)
    (i : ℕ) (hi : i ≤ n) (q : Pt ℤ × Finset (Link ℤ)) (t₀ : ℝ) :
    |iteratedDeriv i (fun t => dirDeriv (fun A => W.a q.2 (translate q.1 (expMul A (magTilde K.b X t)))) 0 es Ys)
        t₀| ≤ C * (∏ r, ‖Ys r‖) * (3 * (pdist (es r₀).1 0 : ℝ) + 3) ^ i * wtd W (d + n) (4 * (d + n) + i) es q := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have hcd : ContDiffAt ℝ n (phiT (W.a q.2) q.2 (translate q.1 (magTilde K.b X t₀)) (βd q.2 q.1 es Ys)) 0 :=
    (hW q.2 _ _ 0 (by rw [norm_zero]; exact hδ) n le_rfl).1
  rw [(dterm_line K X W d hδ' hJ es Ys q t₀).iteratedDeriv_eq i]
  refine (abs_iteratedDeriv_line_le hcd _ t₀ hi).trans ?_
  have h2 := (hW q.2 (translate q.1 (magTilde K.b X t₀)) (βd q.2 q.1 es Ys) 0
    (by rw [norm_zero]; exact hδ) i hi).2
  have hPY : 0 ≤ ∏ r, ‖Ys r‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  by_cases he : ∀ r, (((es r).1 - q.1, (es r).2) : Link ℤ) ∈ q.2
  · have hwq : wtd W (d + n) (4 * (d + n) + i) es q =
        (1 + (dOrigin q.2 : ℝ)) ^ (4 * (d + n) + i) * (cNorm (W.a q.2) q.2 (d + n)).toReal := if_pos he
    rw [hwq]
    exact dterm_arith hC (Nat.cast_nonneg _) ENNReal.toReal_nonneg
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _) h2 (prod_norm_βd_le q.2 q.1 es Ys)
      (norm_rB_aT_le K.b hb X hX q.2 q.1 (es r₀) (he r₀))
  · push Not at he
    obtain ⟨r, hr⟩ := he
    rw [prod_norm_βd_eq_zero q.2 q.1 es Ys hr, mul_zero] at h2
    rw [le_antisymm h2 (norm_nonneg _), zero_mul]
    have hw0 := wtd_nonneg W (d + n) (4 * (d + n) + i) es q
    have he0 : (0 : ℝ) ≤ (pdist (es r₀).1 0 : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg (mul_nonneg hC hPY) (pow_nonneg (by linarith) _)) hw0

/-- The bound of the coefficient of one term. -/
theorem abs_tc_of_iter {f : ℝ → ℝ} {n : ℕ} {B : ℝ} (h : |iteratedDeriv n f 0| ≤ B) :
    |taylorCoeff n f| ≤ (n.factorial : ℝ)⁻¹ * B := by
  unfold taylorCoeff
  rw [abs_div, Nat.abs_cast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end WVert

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.DiffD`
section

open scoped ENNReal Topology
open Filter Set

namespace YMFlow.Lib.Critical
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

open YMFlow.Lib.Taylor

/-- The slice in the chart of `S + p`. -/
def rsl (S : Finset (Link ℤ)) (p : Pt ℤ) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) :
    (Fin d → ℝ) →L[ℝ] (S → Lie N) :=
  YMFlow.Lib.Taylor.sliceL fun r => rv S p (es r) (Ys r)

/-- A term along the slice is the chart along `rsl`. -/
theorem term_rsl (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (hd : DependsOn f (S : Set (Link ℤ)))
    (p : Pt ℤ) (U : Field ℤ (SU N)) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (τ : Fin d → ℝ) :
    f (translate p (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (es i) (Ys i)) U)) =
      chart f S (translate p U) (rsl S p es Ys τ) := by
  unfold chart
  apply hd
  intro l hl
  have hl' : l ∈ S := hl
  simp only [translate, expMul, extendZero, dif_pos hl', rsl, YMFlow.Lib.Taylor.sliceL_apply, rv, rB,
    Finset.sum_apply, Pi.smul_apply, zero_add]

/-- The norm of the slice. -/
theorem norm_rsl_le (S : Finset (Link ℤ)) (p : Pt ℤ) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) :
    ‖rsl S p es Ys‖ ≤ 1 + ∑ r, ‖Ys r‖ := by
  have h0 : 0 ≤ ∑ r, ‖Ys r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun τ => ?_
  rw [rsl, YMFlow.Lib.Taylor.sliceL_apply]
  calc ‖∑ i, τ i • rv S p (es i) (Ys i)‖ ≤ ∑ i, ‖τ‖ * ‖Ys i‖ := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul (norm_le_pi_norm τ i) (norm_rv_le _ _ _ _) (norm_nonneg _) (norm_nonneg _)
    _ = (∑ r, ‖Ys r‖) * ‖τ‖ := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ _ := by nlinarith [norm_nonneg τ]

theorem rsl_eq_zero (S : Finset (Link ℤ)) (p : Pt ℤ) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N)
    (h : ∀ r, (((es r).1 - p, (es r).2) : Link ℤ) ∉ S) : rsl S p es Ys = 0 := by
  ext1 τ
  rw [rsl, YMFlow.Lib.Taylor.sliceL_apply]
  simp only [rv_eq_zero S p _ _ (h _), smul_zero, Finset.sum_const_zero]
  rfl

/-- The weights of the terms which meet the slice. -/
def wqs (W : LocalTerms N c Cj) (n : ℕ) {d : ℕ} (es : Fin d → Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  ∑ r, wq W n (4 * n) (es r) q

theorem summable_wqs (W : LocalTerms N c Cj) (n : ℕ) {d : ℕ} (es : Fin d → Link ℤ) : Summable (wqs W n es) :=
  summable_sum fun r _ => summable_wq W n (4 * n) (es r)

theorem wqs_nonneg (W : LocalTerms N c Cj) (n : ℕ) {d : ℕ} (es : Fin d → Link ℤ) (q : Pt ℤ × Finset (Link ℤ)) :
    0 ≤ wqs W n es q := Finset.sum_nonneg fun _ _ => wq_nonneg _ _ _ _ _

/-- The term of the difference along the slice. -/
def dsl (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) (τ : Fin d → ℝ) : ℝ :=
  chart (W.a q.2) q.2 (translate q.1 U) (rsl q.2 q.1 es Ys τ) - chart (W.a q.2) q.2 (translate q.1 U) 0

/-- The charts of the terms, uniformly. -/
theorem chart_unif (n : ℕ) : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (W : LocalTerms N c Cj) (S : Finset (Link ℤ))
    (U₀ : Field ℤ (SU N)) (v : S → Lie N), ‖v‖ < δ → ∀ j ≤ n,
      ContDiffAt ℝ j (chart (W.a S) S U₀) v ∧ ‖iteratedFDeriv ℝ j (chart (W.a S) S U₀) v‖ ≤
        C * ((1 + (dOrigin S : ℝ)) ^ (4 * n) * (cNorm (W.a S) S n).toReal) := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := wterm_bound (N := N) (c := c) (Cj := Cj) 0 n
  refine ⟨δ, C, hδ, hC, fun W S U₀ v hv j hj => ?_⟩
  obtain ⟨h1, h2⟩ := hb W S U₀ ![] v hv j hj
  rw [phiT_nil] at h1 h2
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, zero_add] at h2
  exact ⟨h1, h2⟩

/-- The derivatives of a function along a linear map, minus a constant. -/
theorem norm_iter_sub_const_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : F → ℝ} (L : E →L[ℝ] F) {Λ B : ℝ} (hΛ : 1 ≤ Λ) (hL : ‖L‖ ≤ Λ) {n i : ℕ} (hi : i ≤ n) {x : E}
    (h0 : ‖f 0‖ ≤ B) (hf : ∀ j ≤ n, ContDiffAt ℝ j f (L x) ∧ ‖iteratedFDeriv ℝ j f (L x)‖ ≤ B) :
    ‖iteratedFDeriv ℝ i (fun y => f (L y) - f 0) x‖ ≤ 2 * B * Λ ^ n := by
  have hB : 0 ≤ B := (norm_nonneg _).trans h0
  have hΛn : 1 ≤ Λ ^ n := one_le_pow₀ hΛ
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [norm_iteratedFDeriv_zero]
    have h1 := (hf 0 (Nat.zero_le _)).2
    rw [norm_iteratedFDeriv_zero] at h1
    calc ‖f (L x) - f 0‖ ≤ ‖f (L x)‖ + ‖f 0‖ := norm_sub_le _ _
      _ ≤ 2 * B * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hΛn (by linarith)
  · have e : iteratedFDeriv ℝ i (fun y => f (L y) - f 0) x = iteratedFDeriv ℝ i (f ∘ L) x := by
      have hc : ContDiffAt ℝ i (f ∘ L) x := (hf i hi).1.comp x L.contDiff.contDiffAt
      have h := fun_iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := i) hc (contDiffAt_const (c := f 0))
      change iteratedFDeriv ℝ i (fun y => (f ∘ L) y - f 0) x = _
      rw [h, iteratedFDeriv_const_of_ne hi0.ne']
      simp
    rw [e, YMFlow.Lib.Taylor.iteratedFDeriv_comp_right_at L (hf i hi).1 le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : ‖L‖ ^ i ≤ Λ ^ n := (pow_le_pow_left₀ (norm_nonneg _) hL i).trans (pow_le_pow_right₀ hΛ hi)
    calc _ ≤ B * Λ ^ n := mul_le_mul (hf i hi).2 h2 (by positivity) hB
      _ ≤ _ := by nlinarith [mul_nonneg hB (zero_le_one.trans hΛn)]

/-- **`W(exp(A)U) - W(U)` along a slice**: smooth at `0`, with the termwise derivatives. -/
theorem diff_slice (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N)
    (n : ℕ) :
    ContDiffAt ℝ n (fun τ : Fin d → ℝ =>
      W.diff U (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (es i) (Ys i)) U)) 0 ∧
    ∀ i ≤ n, iteratedFDeriv ℝ i (fun τ : Fin d → ℝ =>
        W.diff U (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (es i) (Ys i)) U)) 0 =
      ∑' q, iteratedFDeriv ℝ i (dsl W U es Ys q) 0 ∧ Summable fun q => iteratedFDeriv ℝ i (dsl W U es Ys q) 0 := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := chart_unif (N := N) (c := c) (Cj := Cj) n
  set Λ : ℝ := 1 + ∑ r, ‖Ys r‖
  have hΛ : 1 ≤ Λ := by
    have : 0 ≤ ∑ r, ‖Ys r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    simp only [Λ]; linarith
  have hΛ0 : 0 < Λ := by linarith
  have hF : (fun τ : Fin d → ℝ =>
      W.diff U (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (es i) (Ys i)) U)) =
      fun τ => ∑' q, dsl W U es Ys q τ := by
    funext τ
    unfold LocalTerms.diff
    refine tsum_congr fun q => ?_
    rw [dsl, term_rsl (W.a q.2) q.2 (W.dep q.2), term_two_zero]
  have hball : (0 : Fin d → ℝ) ∈ Metric.ball (0 : Fin d → ℝ) (δ / Λ) := Metric.mem_ball_self (div_pos hδ hΛ0)
  have hin : ∀ (q : Pt ℤ × Finset (Link ℤ)), ∀ τ ∈ Metric.ball (0 : Fin d → ℝ) (δ / Λ),
      ‖rsl q.2 q.1 es Ys τ‖ < δ := fun q τ hτ => by
    rw [mem_ball_zero_iff, lt_div_iff₀ hΛ0] at hτ
    refine ((rsl q.2 q.1 es Ys).le_opNorm τ).trans_lt (lt_of_le_of_lt ?_ hτ)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_rsl_le _ _ _ _) (norm_nonneg _)
  have hgc : ∀ q, ContDiffOn ℝ n (dsl W U es Ys q) (Metric.ball 0 (δ / Λ)) := fun q τ hτ =>
    (((hb W q.2 (translate q.1 U) _ (hin q τ hτ) n le_rfl).1.comp τ
      (rsl q.2 q.1 es Ys).contDiff.contDiffAt).sub contDiffAt_const).contDiffWithinAt
  have hgb : ∀ i ≤ n, ∀ q, ∀ τ ∈ Metric.ball (0 : Fin d → ℝ) (δ / Λ),
      ‖iteratedFDeriv ℝ i (dsl W U es Ys q) τ‖ ≤ 2 * (C * wqs W n es q) * Λ ^ n := by
    intro i hi q τ hτ
    by_cases hq : ∃ r, (((es r).1 - q.1, (es r).2) : Link ℤ) ∈ q.2
    · obtain ⟨r, hr⟩ := hq
      have hw : C * ((1 + (dOrigin q.2 : ℝ)) ^ (4 * n) * (cNorm (W.a q.2) q.2 n).toReal) ≤ C * wqs W n es q := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        have e : wq W n (4 * n) (es r) q =
          (1 + (dOrigin q.2 : ℝ)) ^ (4 * n) * (cNorm (W.a q.2) q.2 n).toReal := if_pos hr
        rw [← e]
        exact Finset.single_le_sum (f := fun r => wq W n (4 * n) (es r) q) (fun _ _ => wq_nonneg _ _ _ _ _)
          (Finset.mem_univ r)
      have h00 := (hb W q.2 (translate q.1 U) 0 (by rw [norm_zero]; exact hδ) 0 (Nat.zero_le _)).2
      rw [norm_iteratedFDeriv_zero] at h00
      exact norm_iter_sub_const_le (rsl q.2 q.1 es Ys) hΛ (norm_rsl_le _ _ _ _) hi (h00.trans hw) fun j hj =>
        ⟨(hb W q.2 (translate q.1 U) _ (hin q τ hτ) j hj).1,
          (hb W q.2 (translate q.1 U) _ (hin q τ hτ) j hj).2.trans hw⟩
    · push Not at hq
      have e : dsl W U es Ys q = fun _ => 0 := by
        funext τ; unfold dsl; rw [rsl_eq_zero _ _ _ _ hq]; simp
      rw [e, iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero]
      have := wqs_nonneg W n es q
      positivity
  have hsum : ∀ i ≤ n, Summable ((fun _ q => 2 * (C * wqs W n es q) * Λ ^ n : ℕ → _ → ℝ) i) := fun i _ =>
    (((summable_wqs W n es).mul_left C).mul_left 2).mul_right _
  obtain ⟨hCD, hder⟩ := YMFlow.Lib.Series.contDiffOn_tsum' Metric.isOpen_ball (convex_ball _ _).isPreconnected
    ⟨0, hball⟩ hgc _ hsum hgb
  rw [hF]
  exact ⟨hCD.contDiffAt (Metric.isOpen_ball.mem_nhds hball), fun i hi => ⟨hder i hi 0 hball,
    Summable.of_norm_bounded (hsum i hi) fun q => hgb i hi q 0 hball⟩⟩

/-- The derivatives of order `d ≥ 1` of the difference are those of the action. -/
theorem dirDeriv_diff (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) {d : ℕ} [NeZero d] (es : Fin d → Link ℤ)
    (Ys : Fin d → Lie N) : dirDeriv (fun A => W.diff U (expMul A U)) 0 es Ys = actionDerivZ W U es Ys := by
  obtain ⟨h1, h2⟩ := (diff_slice W U es Ys d).2 d le_rfl
  unfold dirDeriv actionDerivZ
  rw [h1]
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Fin d → ℝ) ℝ (fun i => Pi.single i 1)).map_tsum h2
  simp only [ContinuousMultilinearMap.apply_apply] at h
  rw [h]
  refine tsum_congr fun q => ?_
  unfold dirDeriv
  have hcd : ContDiffAt ℝ d (fun τ : Fin d → ℝ =>
      chart (W.a q.2) q.2 (translate q.1 U) (rsl q.2 q.1 es Ys τ)) 0 := by
    obtain ⟨δ, C, hδ, -, hb⟩ := chart_unif (N := N) (c := c) (Cj := Cj) d
    exact ((hb W q.2 (translate q.1 U) (rsl q.2 q.1 es Ys 0) (by rw [map_zero, norm_zero]; exact hδ) d le_rfl).1).comp
      (0 : Fin d → ℝ) (rsl q.2 q.1 es Ys).contDiff.contDiffAt
  have e : (fun τ : Fin d → ℝ => W.a q.2 (translate q.1
      (expMul ((0 : Field ℤ (Lie N)) + ∑ i, τ i • atLink (es i) (Ys i)) U))) =
      fun τ => chart (W.a q.2) q.2 (translate q.1 U) (rsl q.2 q.1 es Ys τ) :=
    funext fun τ => term_rsl (W.a q.2) q.2 (W.dep q.2) q.1 U es Ys τ
  rw [e]
  have h3 := fun_iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := d) hcd
    (contDiffAt_const (c := chart (W.a q.2) q.2 (translate q.1 U) 0))
  change (iteratedFDeriv ℝ d (fun τ => chart (W.a q.2) q.2 (translate q.1 U) (rsl q.2 q.1 es Ys τ) -
    chart (W.a q.2) q.2 (translate q.1 U) 0) 0) _ = _
  rw [h3, iteratedFDeriv_const_of_ne (NeZero.ne d)]
  simp

end YMFlow.Lib.Critical

end
