module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.PSeries
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor34
public import YMFlow.Lib.Ward.Ward02
public import YMFlow.Lib.Ward.Ward03
public import YMFlow.Lib.Ward.Ward04
public import YMFlow.Lib.Ward.Ward05
public import YMFlow.Lib.Ward.Ward07
public import YMFlow.Lib.Ward.Ward08
public import YMFlow.Lib.Ward.Ward09

/-!
# YMFlow.Lib.Ward.Ward10

Library subject `Ward`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.Cut`
- `YMFlow.M3.Proofs.Ward.GT`
- `YMFlow.M3.Proofs.Ward.Cut2`
- `YMFlow.M3.Proofs.Ward.Cv`
- `YMFlow.M3.Proofs.Ward.Cut3`
- `YMFlow.M3.Proofs.Ward.Dc`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

/-- The cutoff: bounded by one, zero at the distances `≥ 2R`. -/
structure IsCut (ψ : (Dir → ℝ) → ℝ) (R : ℝ) : Prop where
  R0 : 0 ≤ R
  le : ∀ x, |ψ x| ≤ 1
  zero : ∀ x, 2 * R < enorm4 x → ψ x = 0

theorem isCut_chi {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) : IsCut (chiR χ R) R := by
  have hR0 : 0 < R := by linarith
  have e0 : ∀ x : Dir → ℝ, 0 ≤ esq x := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨hR0.le, fun x => ?_, fun x hx => ?_⟩
  · have := hχ.2.1 (esq x / R ^ 2) (by have := e0 x; positivity)
    unfold chiR
    rw [abs_of_nonneg this.1]; exact this.2
  · refine hχ.2.2.2 _ ?_
    rw [le_div_iff₀ (by positivity)]
    have h1 : esq x = enorm4 x ^ 2 := (Real.sq_sqrt (e0 x)).symm
    rw [h1]
    nlinarith

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]

theorem tT_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) : tT f = tT g := by
  refine T3.ext fun n => ?_
  rw [tT_apply, tT_apply]
  unfold taylorCoeff
  rw [Filter.EventuallyEq.iteratedDeriv_eq _ h]

theorem tT_add {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    tT (fun t => f t + g t) = tT f + tT g := by
  refine T3.ext fun n => ?_
  rw [tT, T3.mk_apply, YMFlow.Lib.Taylor.tay_add hf hg]
  rfl

theorem tT_zero : tT (fun _ => 0) = 0 := by rw [tT_const, zero_smul]

theorem tT_mul_const {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (a : ℝ) : tT (fun t => f t * a) = tT f * (a • (1 : T3)) := by
  rw [tT_mul hf contDiffAt_const, tT_const]

/-- The list derivatives of the components of `𝒟`. -/
def vDl (v : Ix → GLab N → ℝ → Lie N → Lie N) (l : List (Ix × LieIdx N)) (k : Ix × LieIdx N) (φ : GLab N) (t : ℝ) : ℝ :=
  YMFlow.Lib.Taylor.dD (fun A : Ix → Lie N => inner ℝ (lieBasis N k.2) (v k.1 φ t (A k.1))) 0 (l.map dL)

/-- The vertices of a gauge invariant stationary action on a space of fields, as functions of `t`. -/
structure ActOk (supp : Pt ℤ → Finset Ix) (v : Ix → GLab N → ℝ → Lie N → Lie N)
    (Φ : List (Ix × LieIdx N) → ℝ → ℝ) : Prop where
  cd : ∀ i l, ContDiffAt ℝ 2 (Φ (i :: l)) 0
  perm : ∀ {l l' : List (Ix × LieIdx N)}, l.Perm l' → ∀ t, Φ l t = Φ l' t
  hs : ∀ (l : List (Ix × LieIdx N)) (φ : GLab N) (t : ℝ), ∑ k ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)),
    ((YMFlow.Lib.Graphs.split l).map fun pq => Φ (pq.1 ++ [k]) t * vDl v pq.2 k φ t).sum = 0
  st : ∀ k, ∀ᶠ t in 𝓝 (0 : ℝ), Φ [k] t = 0

/-- The smoothness in `t` of the derivatives of `𝒟` and of the Haar density. -/
structure GaugeT (v : Ix → GLab N → ℝ → Lie N → Lie N) (h : Ix → ℝ → Lie N → ℝ) : Prop where
  c0 : ∀ k φ, ContDiffAt ℝ 2 (vD0 v k φ) 0
  c1 : ∀ i k φ, ContDiffAt ℝ 2 (vD1 v i k φ) 0
  c2 : ∀ i j k φ, ContDiffAt ℝ 2 (vD2 v i j k φ) 0
  ch : ∀ i j, ContDiffAt ℝ 2 (vH2 h i j) 0

/-- **The bundle of a space of fields.** -/
def mkVD (wF : Ix × LieIdx N → ℝ) (wG : GLab N → ℝ) (supp : Pt ℤ → Finset Ix) (v : Ix → GLab N → ℝ → Lie N → Lie N)
    (h : Ix → ℝ → Lie N → ℝ) (Φ W : List (Ix × LieIdx N) → ℝ → ℝ) : VD (Ix × LieIdx N) (GLab N) where
  wF := wF
  wG := wG
  K i j := tT (Φ [i, j])
  D k φ := tT (vD0 v k φ)
  S i a b := tT (Φ [i, a, b])
  V4 i j a b := tT (Φ [i, j, a, b])
  D1 i k φ := tT (vD1 v i k φ)
  D2 i j k φ := tT (vD2 v i j k φ)
  W1 k := tT (W [k])
  W2 i j := tT fun t => W [i, j] t + vH2 h i j t
  CC φ ω ψ := if ω.1 = φ.1 then sC φ ω.2 ψ • (1 : T3) else 0
  supp φ := supp φ.1 ×ˢ Finset.univ

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.ActOk

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]
variable {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N} {h : Ix → ℝ → Lie N → ℝ}
  {Φ W : List (Ix × LieIdx N) → ℝ → ℝ}

theorem s1 (a : ActOk supp v Φ) (g : GaugeV supp v h) (φ : GLab N) (i : Ix × LieIdx N) (t : ℝ) :
    ∑ k ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), (Φ [i, k] t * vD0 v k φ t + Φ [k] t * vD1 v i k φ t) = 0 := by
  refine (Finset.sum_congr rfl fun k _ => ?_).trans (a.hs [i] φ t)
  simp only [YMFlow.Lib.Graphs.split, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, add_zero,
    vDl, g.dD0, g.dD1]

theorem s2 (a : ActOk supp v Φ) (g : GaugeV supp v h) (φ : GLab N) (i j : Ix × LieIdx N) {t : ℝ}
    (ht : ∀ k ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), Φ [k] t = 0) :
    ∑ k ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)),
      (Φ [i, j, k] t * vD0 v k φ t + vD1 v i k φ t * Φ [k, j] t + Φ [i, k] t * vD1 v j k φ t) = 0 := by
  refine (Finset.sum_congr rfl fun k hk => ?_).trans (a.hs [i, j] φ t)
  simp only [YMFlow.Lib.Graphs.split, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, add_zero,
    vDl, g.dD0, g.dD1, g.dD2, ht k hk]
  rw [a.perm (List.Perm.swap j k []) t]
  ring

theorem s3 (a : ActOk supp v Φ) (g : GaugeV supp v h) (φ : GLab N) (i p q : Ix × LieIdx N) {t : ℝ}
    (ht : ∀ k ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), Φ [k] t = 0) :
    ∑ k ∈ supp φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)),
      (Φ [i, k, p, q] t * vD0 v k φ t + Φ [i, p, k] t * vD1 v q k φ t + Φ [i, q, k] t * vD1 v p k φ t +
        Φ [p, q, k] t * vD1 v i k φ t + Φ [i, k] t * vD2 v p q k φ t + Φ [p, k] t * vD2 v i q k φ t +
        Φ [q, k] t * vD2 v i p k φ t) = 0 := by
  refine (Finset.sum_congr rfl fun k hk => ?_).trans (a.hs [i, p, q] φ t)
  simp only [YMFlow.Lib.Graphs.split, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, add_zero,
    vDl, g.dD0, g.dD1, g.dD2, ht k hk]
  have e : Φ [i, k, p, q] t = Φ [i, p, q, k] t :=
    a.perm (((List.Perm.swap p k [q]).trans ((List.Perm.swap q k []).cons p)).cons i) t
  rw [e]
  ring

end YMFlow.Lib.Ward.ActOk

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]
variable {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N} {h : Ix → ℝ → Lie N → ℝ}
  {Φ W : List (Ix × LieIdx N) → ℝ → ℝ}

theorem ev_fin {ι : Type*} (s : Finset ι) {p : ι → ℝ → Prop} (hp : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), p i t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ s, p i t := (Filter.eventually_all_finset s).2 fun i _ => hp i

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]
variable {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N} {h : Ix → ℝ → Lie N → ℝ}
  {Φ W : List (Ix × LieIdx N) → ℝ → ℝ}
variable {wF : Ix × LieIdx N → ℝ} {wG : GLab N → ℝ}

/-- `S𝒟 + 𝒟_i𝒦 + 𝒦𝒟_j = 0`. -/
theorem mkVD_S2 (g : GaugeV supp v h) (gt : GaugeT v h) (a : ActOk supp v Φ) (φ : GLab N) (i j : Ix × LieIdx N) :
    ∑ k ∈ (mkVD wF wG supp v h Φ W).supp φ, ((mkVD wF wG supp v h Φ W).S i j k * (mkVD wF wG supp v h Φ W).D k φ +
      (mkVD wF wG supp v h Φ W).D1 i k φ * (mkVD wF wG supp v h Φ W).K k j +
      (mkVD wF wG supp v h Φ W).K i k * (mkVD wF wG supp v h Φ W).D1 j k φ) = 0 := by
  have c1 : ∀ k, ContDiffAt ℝ 2 (fun t => Φ [i, j, k] t * vD0 v k φ t) 0 := fun k => (a.cd _ _).mul (gt.c0 k φ)
  have c2 : ∀ k, ContDiffAt ℝ 2 (fun t => vD1 v i k φ t * Φ [k, j] t) 0 := fun k => (gt.c1 i k φ).mul (a.cd _ _)
  have c3 : ∀ k, ContDiffAt ℝ 2 (fun t => Φ [i, k] t * vD1 v j k φ t) 0 := fun k => (a.cd _ _).mul (gt.c1 j k φ)
  have e := tT_congr ((ev_fin _ a.st).mono fun t ht => a.s2 g φ i j ht)
  rw [tT_zero, YMFlow.Lib.Ward.tT_sum _ _ fun k => ((c1 k).add (c2 k)).add (c3 k)] at e
  refine (Finset.sum_congr rfl fun k _ => ?_).trans e
  rw [tT_add ((c1 k).add (c2 k)) (c3 k), tT_add (c1 k) (c2 k), tT_mul (a.cd _ _) (gt.c0 k φ), tT_mul (gt.c1 i k φ) (a.cd _ _),
    tT_mul (a.cd _ _) (gt.c1 j k φ)]
  rfl

/-- The derivative of `S2`. -/
theorem mkVD_S3 (g : GaugeV supp v h) (gt : GaugeT v h) (a : ActOk supp v Φ) (φ : GLab N) (i p q : Ix × LieIdx N) :
    ∑ k ∈ (mkVD wF wG supp v h Φ W).supp φ, ((mkVD wF wG supp v h Φ W).V4 i k p q * (mkVD wF wG supp v h Φ W).D k φ +
      (mkVD wF wG supp v h Φ W).S i p k * (mkVD wF wG supp v h Φ W).D1 q k φ +
      (mkVD wF wG supp v h Φ W).S i q k * (mkVD wF wG supp v h Φ W).D1 p k φ +
      (mkVD wF wG supp v h Φ W).S p q k * (mkVD wF wG supp v h Φ W).D1 i k φ +
      (mkVD wF wG supp v h Φ W).K i k * (mkVD wF wG supp v h Φ W).D2 p q k φ +
      (mkVD wF wG supp v h Φ W).K p k * (mkVD wF wG supp v h Φ W).D2 i q k φ +
      (mkVD wF wG supp v h Φ W).K q k * (mkVD wF wG supp v h Φ W).D2 i p k φ) = 0 := by
  have c1 : ∀ k, ContDiffAt ℝ 2 (fun t => Φ [i, k, p, q] t * vD0 v k φ t) 0 := fun k => (a.cd _ _).mul (gt.c0 k φ)
  have c2 : ∀ k, ContDiffAt ℝ 2 (fun t => Φ [i, p, k] t * vD1 v q k φ t) 0 := fun k => (a.cd _ _).mul (gt.c1 q k φ)
  have c3 : ∀ k, ContDiffAt ℝ 2 (fun t => Φ [i, q, k] t * vD1 v p k φ t) 0 := fun k => (a.cd _ _).mul (gt.c1 p k φ)
  have c4 : ∀ k, ContDiffAt ℝ 2 (fun t => Φ [p, q, k] t * vD1 v i k φ t) 0 := fun k => (a.cd _ _).mul (gt.c1 i k φ)
  have c5 : ∀ k, ContDiffAt ℝ 2 (fun t => Φ [i, k] t * vD2 v p q k φ t) 0 := fun k => (a.cd _ _).mul (gt.c2 p q k φ)
  have c6 : ∀ k, ContDiffAt ℝ 2 (fun t => Φ [p, k] t * vD2 v i q k φ t) 0 := fun k => (a.cd _ _).mul (gt.c2 i q k φ)
  have c7 : ∀ k, ContDiffAt ℝ 2 (fun t => Φ [q, k] t * vD2 v i p k φ t) 0 := fun k => (a.cd _ _).mul (gt.c2 i p k φ)
  have c12 := fun k => (c1 k).add (c2 k)
  have c13 := fun k => (c12 k).add (c3 k)
  have c14 := fun k => (c13 k).add (c4 k)
  have c15 := fun k => (c14 k).add (c5 k)
  have c16 := fun k => (c15 k).add (c6 k)
  have e := tT_congr ((ev_fin _ a.st).mono fun t ht => a.s3 g φ i p q ht)
  rw [tT_zero, YMFlow.Lib.Ward.tT_sum _ _ fun k => (c16 k).add (c7 k)] at e
  refine (Finset.sum_congr rfl fun k _ => ?_).trans e
  rw [tT_add (c16 k) (c7 k), tT_add (c15 k) (c6 k), tT_add (c14 k) (c5 k), tT_add (c13 k) (c4 k), tT_add (c12 k) (c3 k),
    tT_add (c1 k) (c2 k), tT_mul (a.cd _ _) (gt.c0 k φ), tT_mul (a.cd _ _) (gt.c1 q k φ), tT_mul (a.cd _ _) (gt.c1 p k φ),
    tT_mul (a.cd _ _) (gt.c1 i k φ), tT_mul (a.cd _ _) (gt.c2 p q k φ), tT_mul (a.cd _ _) (gt.c2 i q k φ),
    tT_mul (a.cd _ _) (gt.c2 i p k φ)]
  rfl

theorem mkVD_W1 (a : ActOk supp v W) (k : Ix × LieIdx N) : (mkVD wF wG supp v h Φ W).W1 k = 0 := by
  exact (tT_congr (a.st k)).trans tT_zero

/-- The sum over the gauge labels against the structure constants. -/
theorem tsum_CC (f : GLab N → T3) (φ ψ : GLab N) :
    ∑' ω, f ω * (mkVD wF wG supp v h Φ W).CC φ ω ψ = ∑ c, f (φ.1, c) * (sC φ c ψ • (1 : T3)) := by
  rw [tsum_eq_sum (s := ({φ.1} : Finset (Pt ℤ)) ×ˢ (Finset.univ : Finset (LieIdx N))) fun ω hω => ?_]
  · rw [Finset.sum_product, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun c _ => ?_
    show _ * (if φ.1 = φ.1 then _ else _) = _
    rw [if_pos rfl]
  · have : ω.1 ≠ φ.1 := fun h => hω (Finset.mem_product.2 ⟨Finset.mem_singleton.2 h, Finset.mem_univ _⟩)
    show _ * (if ω.1 = φ.1 then _ else _) = _
    rw [if_neg this, mul_zero]

theorem mkVD_C0 (g : GaugeV supp v h) (gt : GaugeT v h) (φ ψ : GLab N) (k : Ix × LieIdx N) :
    ∑ j ∈ (mkVD wF wG supp v h Φ W).supp φ, (mkVD wF wG supp v h Φ W).D j φ * (mkVD wF wG supp v h Φ W).D1 j k ψ =
      ∑ j ∈ (mkVD wF wG supp v h Φ W).supp ψ, (mkVD wF wG supp v h Φ W).D j ψ * (mkVD wF wG supp v h Φ W).D1 j k φ +
        ∑' ω, (mkVD wF wG supp v h Φ W).D k ω * (mkVD wF wG supp v h Φ W).CC φ ω ψ := by
  have e := tT_congr (Eventually.of_forall fun t => g.c0 φ ψ k t)
  have c : ∀ φ ψ j, ContDiffAt ℝ 2 (fun t => vD0 v j φ t * vD1 v j k ψ t) 0 := fun φ ψ j => (gt.c0 j φ).mul (gt.c1 j k ψ)
  have c' : ∀ c, ContDiffAt ℝ 2 (fun t => vD0 v k (φ.1, c) t * sC φ c ψ) 0 := fun c => (gt.c0 k _).mul contDiffAt_const
  rw [YMFlow.Lib.Ward.tT_sum _ _ (c φ ψ), tT_add (ContDiffAt.sum fun j _ => c ψ φ j) (ContDiffAt.sum fun x _ => c' x), YMFlow.Lib.Ward.tT_sum _ _ (c ψ φ),
    YMFlow.Lib.Ward.tT_sum _ _ c'] at e
  rw [tsum_CC]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (e.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun x _ => ?_)))
  · rw [tT_mul (gt.c0 j φ) (gt.c1 j k ψ)]; rfl
  · rw [tT_mul (gt.c0 j ψ) (gt.c1 j k φ)]; rfl
  · rw [tT_mul_const (gt.c0 k _)]; rfl

theorem mkVD_C1 (g : GaugeV supp v h) (gt : GaugeT v h) (φ ψ : GLab N) (i k : Ix × LieIdx N) :
    ∑ j ∈ (mkVD wF wG supp v h Φ W).supp φ, ((mkVD wF wG supp v h Φ W).D1 i j φ * (mkVD wF wG supp v h Φ W).D1 j k ψ +
      (mkVD wF wG supp v h Φ W).D j φ * (mkVD wF wG supp v h Φ W).D2 i j k ψ) =
      ∑ j ∈ (mkVD wF wG supp v h Φ W).supp ψ, ((mkVD wF wG supp v h Φ W).D1 i j ψ * (mkVD wF wG supp v h Φ W).D1 j k φ +
        (mkVD wF wG supp v h Φ W).D j ψ * (mkVD wF wG supp v h Φ W).D2 i j k φ) +
        ∑' ω, (mkVD wF wG supp v h Φ W).D1 i k ω * (mkVD wF wG supp v h Φ W).CC φ ω ψ := by
  have e := tT_congr (Eventually.of_forall fun t => g.c1 φ ψ i k t)
  have a1 : ∀ φ ψ j, ContDiffAt ℝ 2 (fun t => vD1 v i j φ t * vD1 v j k ψ t) 0 := fun φ ψ j => (gt.c1 i j φ).mul (gt.c1 j k ψ)
  have a2 : ∀ φ ψ j, ContDiffAt ℝ 2 (fun t => vD0 v j φ t * vD2 v i j k ψ t) 0 := fun φ ψ j => (gt.c0 j φ).mul (gt.c2 i j k ψ)
  have c := fun φ ψ j => (a1 φ ψ j).add (a2 φ ψ j)
  have c' : ∀ c, ContDiffAt ℝ 2 (fun t => vD1 v i k (φ.1, c) t * sC φ c ψ) 0 := fun c => (gt.c1 i k _).mul contDiffAt_const
  rw [YMFlow.Lib.Ward.tT_sum _ _ (c φ ψ), tT_add (ContDiffAt.sum fun j _ => c ψ φ j) (ContDiffAt.sum fun x _ => c' x), YMFlow.Lib.Ward.tT_sum _ _ (c ψ φ),
    YMFlow.Lib.Ward.tT_sum _ _ c'] at e
  rw [tsum_CC]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (e.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun x _ => ?_)))
  · rw [tT_add (a1 φ ψ j) (a2 φ ψ j), tT_mul (gt.c1 i j φ) (gt.c1 j k ψ), tT_mul (gt.c0 j φ) (gt.c2 i j k ψ)]; rfl
  · rw [tT_add (a1 ψ φ j) (a2 ψ φ j), tT_mul (gt.c1 i j ψ) (gt.c1 j k φ), tT_mul (gt.c0 j ψ) (gt.c2 i j k φ)]; rfl
  · rw [tT_mul_const (gt.c1 i k _)]; rfl

theorem mkVD_trC (φ : GLab N) : ∑' ψ, (mkVD wF wG supp v h Φ W).CC φ ψ ψ = 0 := by
  rw [tsum_congr fun ψ => show (mkVD wF wG supp v h Φ W).CC φ ψ ψ = 0 from ?_, tsum_zero]
  show (if ψ.1 = φ.1 then sC φ ψ.2 ψ • (1 : T3) else 0) = 0
  split_ifs with e
  · have : ψ = (φ.1, ψ.2) := Prod.ext e rfl
    rw [this, sC_trace, zero_smul]
  · rfl

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.IsWt

theorem comp {ι κ : Type} {w : ι → ℝ} (h : IsWt w) {g : κ → ι} (hg : Function.Injective g) :
    IsWt fun k => w (g k) := ⟨fun _ => h.one_le _, h.summ.comp_injective hg⟩

end YMFlow.Lib.Ward.IsWt

namespace YMFlow.Lib.Ward

/-- `F⁵`, `F³` as functions. -/
def fin5E (F : Type) : (Fin 5 → F) ≃ F × F × F × F × F where
  toFun p := (p 0, p 1, p 2, p 3, p 4)
  invFun q := ![q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2]
  left_inv p := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem n3_smul_le {r : ℝ} (hr : |r| ≤ 1) (a : T3) : n3 (r • a) ≤ n3 a := by
  rw [n3_smul]; exact mul_le_of_le_one_left (n3_nonneg a) hr

theorem n3_mul_five (a b c d e : T3) : n3 (a * b * c * d * e) ≤ n3 a * n3 b * (n3 c * n3 d * n3 e) := by
  have h1 := n3_mul_le (a * b * c * d) e
  have h2 := n3_mul_four a b c d
  calc _ ≤ n3 a * n3 b * n3 c * n3 d * n3 e := h1.trans (mul_le_mul_of_nonneg_right h2 (n3_nonneg e))
    _ = _ := by ring

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {F Gp : Type} {v : VD F Gp} {pF : F → Dir → ℝ} {pG : Gp → Dir → ℝ} {G : F → F → T3} {Nk : Gp → F → T3}
  {ψ : (Dir → ℝ) → ℝ} {R : ℝ}

/-- The label of the second vertex is near the cell. -/
theorem near {x y z x' y' z' : Dir → ℝ} (h : enorm4 ((1 / 3 : ℝ) • (x + y + z) - (1 / 3 : ℝ) • (x' + y' + z')) ≤ 2 * R) :
    1 + enorm4 x' ≤ (1 + enorm4 x) * (1 + 2 * R) * (dd x y * dd x z * (dd x' y' * dd x' z')) := by
  set c := (1 / 3 : ℝ) • (x + y + z)
  set c' := (1 / 3 : ℝ) • (x' + y' + z')
  have a1 : dd x c ≤ dd x y * dd x z := dd_centre x y z
  have a2 : dd x' c' ≤ dd x' y' * dd x' z' := dd_centre x' y' z'
  have a3 : dd c c' ≤ 1 + 2 * R := by unfold dd; linarith
  have p1 := one_le_dd x c
  have p2 := one_le_dd x' c'
  have p3 := one_le_dd c c'
  have hx := YMFlow.Lib.Misc.enorm4_nonneg x
  have a4 : dd x x' ≤ dd x c * (dd c c' * dd x' c') := by
    refine (dd_tri x c x').trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [dd_comm x' c']; exact dd_tri c c' x'
  have a5 : dd x c * (dd c c' * dd x' c') ≤ dd x y * dd x z * ((1 + 2 * R) * (dd x' y' * dd x' z')) :=
    mul_le_mul a1 (mul_le_mul a3 a2 (by linarith) (by linarith)) (by positivity) (by linarith)
  calc 1 + enorm4 x' ≤ (1 + enorm4 x) * dd x x' := w_le_dd _ _
    _ ≤ (1 + enorm4 x) * (dd x y * dd x z * ((1 + 2 * R) * (dd x' y' * dd x' z'))) :=
        mul_le_mul_of_nonneg_left (a4.trans a5) (by linarith)
    _ = _ := by ring

/-- The bound of three lines by the weights of their ends. -/
theorem three_lines {Cg wi w0 w1 w2 w3 w4 a b c : ℝ} {k : ℕ} (hC : 0 ≤ Cg) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (p0 : 0 ≤ wi) (q0 : 0 ≤ w0) (q2 : 0 ≤ w2) (q3 : 0 ≤ w3)
    (h1 : a ≤ Cg * (wi ^ k * w2 ^ k)) (h2 : b ≤ Cg * (w0 ^ k * w3 ^ k)) (h3 : c ≤ Cg * (w1 ^ k * w4 ^ k)) :
    a * b * c ≤ Cg ^ 3 * wi ^ k * (w0 * (w1 * (w2 * (w3 * w4)))) ^ k := by
  calc a * b * c ≤ Cg * (wi ^ k * w2 ^ k) * (Cg * (w0 ^ k * w3 ^ k)) * (Cg * (w1 ^ k * w4 ^ k)) :=
        mul_le_mul (mul_le_mul h1 h2 hb (by positivity)) h3 hc (by positivity)
    _ = _ := by ring

/-- The cubic graph converges absolutely. -/
theorem cubic_sm (h : Str v pF pG) (hF : IsWt v.wF) (hG : GG v.wF v.wF G) (hψ : IsCut ψ R) (i : F) :
    Sm fun l : Fin 5 → F => ψ ((1 / 3 : ℝ) • (pF i + pF (l 0) + pF (l 1)) -
      (1 / 3 : ℝ) • (pF (l 2) + pF (l 3) + pF (l 4))) •
        (v.S i (l 0) (l 1) * v.S (l 2) (l 3) (l 4) * G i (l 2) * G (l 0) (l 3) * G (l 1) (l 4)) := by
  obtain ⟨kg, Cg, hCg, hg⟩ := hG
  obtain ⟨m, hm⟩ := h.S
  have hR := hψ.R0
  have wi := h.F1 i
  have w0 : ∀ j, 0 ≤ v.wF j := fun j => zero_le_one.trans (h.F1 j)
  have d0 : ∀ x y : Dir → ℝ, 0 ≤ dd x y := fun x y => zero_le_one.trans (one_le_dd x y)
  have nr : ∀ l : Fin 5 → F, enorm4 ((1 / 3 : ℝ) • (pF i + pF (l 0) + pF (l 1)) -
      (1 / 3 : ℝ) • (pF (l 2) + pF (l 3) + pF (l 4))) ≤ 2 * R → v.wF (l 2) ≤ v.wF i * (1 + 2 * R) *
        (dd (pF i) (pF (l 0)) * dd (pF i) (pF (l 1)) * (dd (pF (l 2)) (pF (l 3)) * dd (pF (l 2)) (pF (l 4)))) :=
    fun l hl => by rw [h.wF, h.wF]; exact near hl
  have hc : 1 ≤ v.wF i * (1 + 2 * R) := one_le_mul_of_one_le_of_one_le wi (by linarith)
  have hwc : v.wF i ≤ v.wF i * (1 + 2 * R) := le_mul_of_one_le_right (by linarith) (by linarith)
  refine core_sm (W := fun l => v.wF (l 0) * (v.wF (l 1) * (v.wF (l 2) * (v.wF (l 3) * v.wF (l 4)))))
    (D1 := fun l => dd (pF i) (pF (l 0)) * dd (pF i) (pF (l 1)))
    (D2 := fun l => dd (pF (l 2)) (pF (l 3)) * dd (pF (l 2)) (pF (l 4)))
    (V1 := fun l => v.S i (l 0) (l 1)) (V2 := fun l => v.S (l 2) (l 3) (l 4)) (c := v.wF i * (1 + 2 * R))
    (P := fun l => enorm4 ((1 / 3 : ℝ) • (pF i + pF (l 0) + pF (l 1)) -
      (1 / 3 : ℝ) • (pF (l 2) + pF (l 3) + pF (l 4))) ≤ 2 * R) (A := Cg ^ 3 * v.wF i ^ kg) (k := kg)
    ((hF.prod (hF.prod (hF.prod (hF.prod hF)))).comp (fin5E F).injective) (by have := w0 i; positivity) hc
    (fun l => one_le_mul_of_one_le_of_one_le (one_le_dd _ _) (one_le_dd _ _))
    (fun l => one_le_mul_of_one_le_of_one_le (one_le_dd _ _) (one_le_dd _ _)) (fun l hl => ?_) (fun l _ => ?_)
    (fun K => ?_) ⟨m, fun K => ?_⟩ fun l hl => ?_
  · rw [hψ.zero _ (not_le.1 hl), zero_smul]
  · refine (n3_smul_le (hψ.le _) _).trans ((n3_mul_five _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (n3_nonneg _) (n3_nonneg _))))
    exact three_lines hCg (n3_nonneg _) (n3_nonneg _) (w0 _) (w0 _) (w0 _) (w0 _) (hg _ _) (hg _ _)
      (hg _ _)
  · obtain ⟨C, hC, k⟩ := hm K
    exact ⟨C * v.wF i ^ m, mul_nonneg hC (pow_nonneg (w0 i) m), fun l => k (i, l 0, l 1)⟩
  · obtain ⟨C, hC, k⟩ := hm K
    exact ⟨C, hC, fun l hl => (k (l 2, l 3, l 4)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (w0 _) (nr l hl) m) hC)⟩
  · have f1 := fac2 (one_le_dd (pF i) (pF (l 0))) (one_le_dd (pF i) (pF (l 1)))
    have f2 := fac2 (one_le_dd (pF (l 2)) (pF (l 3))) (one_le_dd (pF (l 2)) (pF (l 4)))
    exact five_le hc (one_le_mul_of_one_le_of_one_le (one_le_dd _ _) (one_le_dd _ _))
      (one_le_mul_of_one_le_of_one_le (one_le_dd _ _) (one_le_dd _ _)) (w0 _) (w0 _) (w0 _) (w0 _) (w0 _)
      ((h.FF i _).trans (mul_le_mul hwc f1.1 (d0 _ _) (by linarith)))
      ((h.FF i _).trans (mul_le_mul hwc f1.2 (d0 _ _) (by linarith))) (nr l hl)
      ((h.FF _ _).trans (mul_le_mul_of_nonneg_left f2.1 (w0 _)))
      ((h.FF _ _).trans (mul_le_mul_of_nonneg_left f2.2 (w0 _)))

/-- The ghost graph converges absolutely. -/
theorem ghost_sm (h : Str v pF pG) (hF : IsWt v.wF) (hGp : IsWt v.wG) (hG : GG v.wF v.wF G) (hN : GG v.wG v.wF Nk)
    (hψ : IsCut ψ R) (i : F) : Sm fun p : F × Gp × F × Gp × F => ψ (pF i - pF p.1) •
      (Nk p.2.1 p.2.2.1 * v.D1 i p.2.2.1 p.2.2.2.1 * Nk p.2.2.2.1 p.2.2.2.2 * v.D1 p.1 p.2.2.2.2 p.2.1 * G i p.1) := by
  obtain ⟨kg, Cg, hCg, hg⟩ := hG
  obtain ⟨kn, Cn, hCn, hn⟩ := hN
  obtain ⟨m, hm⟩ := h.D1
  have hR := hψ.R0
  have wi := h.F1 i
  have w0 : ∀ j, 0 ≤ v.wF j := fun j => zero_le_one.trans (h.F1 j)
  have g0 : ∀ j, 0 ≤ v.wG j := fun j => zero_le_one.trans (h.G1 j)
  have d0 : ∀ x y : Dir → ℝ, 0 ≤ dd x y := fun x y => zero_le_one.trans (one_le_dd x y)
  have hc : 1 ≤ v.wF i * (1 + 2 * R) := one_le_mul_of_one_le_of_one_le wi (by linarith)
  have hwc : v.wF i ≤ v.wF i * (1 + 2 * R) := le_mul_of_one_le_right (by linarith) (by linarith)
  have nr : ∀ p : F × Gp × F × Gp × F, enorm4 (pF i - pF p.1) ≤ 2 * R → v.wF p.1 ≤ v.wF i * (1 + 2 * R) :=
    fun p hp => (h.FF i p.1).trans (mul_le_mul_of_nonneg_left (by unfold dd; linarith) (w0 i))
  -- common constants of the lines
  have hg' : ∀ a b, n3 (G a b) ≤ (Cg + Cn) * (v.wF a ^ (kg + kn) * v.wF b ^ (kg + kn)) := fun a b =>
    (hg a b).trans (mul_le_mul (by linarith) (mul_le_mul (pow_le_pow_right₀ (h.F1 a) (by omega))
      (pow_le_pow_right₀ (h.F1 b) (by omega)) (pow_nonneg (w0 b) _) (pow_nonneg (w0 a) _))
      (mul_nonneg (pow_nonneg (w0 a) _) (pow_nonneg (w0 b) _)) (by linarith))
  have hn' : ∀ a b, n3 (Nk a b) ≤ (Cg + Cn) * (v.wG a ^ (kg + kn) * v.wF b ^ (kg + kn)) := fun a b =>
    (hn a b).trans (mul_le_mul (by linarith) (mul_le_mul (pow_le_pow_right₀ (h.G1 a) (by omega))
      (pow_le_pow_right₀ (h.F1 b) (by omega)) (pow_nonneg (w0 b) _) (pow_nonneg (g0 a) _))
      (mul_nonneg (pow_nonneg (g0 a) _) (pow_nonneg (w0 b) _)) (by linarith))
  refine core_sm (W := fun p => v.wF p.1 * (v.wG p.2.1 * (v.wF p.2.2.1 * (v.wG p.2.2.2.1 * v.wF p.2.2.2.2))))
    (D1 := fun p => dd (pF i) (pF p.2.2.1) * dd (pF i) (pG p.2.2.2.1))
    (D2 := fun p => dd (pF p.1) (pF p.2.2.2.2) * dd (pF p.1) (pG p.2.1))
    (V1 := fun p => v.D1 i p.2.2.1 p.2.2.2.1) (V2 := fun p => v.D1 p.1 p.2.2.2.2 p.2.1)
    (c := v.wF i * (1 + 2 * R)) (P := fun p => enorm4 (pF i - pF p.1) ≤ 2 * R)
    (A := (Cg + Cn) ^ 3 * v.wF i ^ (kg + kn)) (k := kg + kn)
    (hF.prod (hGp.prod (hF.prod (hGp.prod hF)))) (by have := w0 i; positivity) hc
    (fun l => one_le_mul_of_one_le_of_one_le (one_le_dd _ _) (one_le_dd _ _))
    (fun l => one_le_mul_of_one_le_of_one_le (one_le_dd _ _) (one_le_dd _ _)) (fun p hp => ?_) (fun p _ => ?_)
    (fun K => ?_) ⟨m, fun K => ?_⟩ fun p hp => ?_
  · rw [hψ.zero _ (not_le.1 hp), zero_smul]
  · refine (n3_smul_le (hψ.le _) _).trans ?_
    have e : Nk p.2.1 p.2.2.1 * v.D1 i p.2.2.1 p.2.2.2.1 * Nk p.2.2.2.1 p.2.2.2.2 * v.D1 p.1 p.2.2.2.2 p.2.1 * G i p.1 =
        v.D1 i p.2.2.1 p.2.2.2.1 * v.D1 p.1 p.2.2.2.2 p.2.1 * G i p.1 * Nk p.2.1 p.2.2.1 *
          Nk p.2.2.2.1 p.2.2.2.2 := by ring
    rw [e]
    refine (n3_mul_five _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (n3_nonneg _) (n3_nonneg _)))
    refine (three_lines (by linarith) (n3_nonneg _) (n3_nonneg _) (w0 _) (g0 _) (w0 _) (w0 _) (hg' _ _)
      (hn' _ _) (hn' _ _)).trans (le_of_eq (by ring))
  · obtain ⟨C, hC, k⟩ := hm K
    exact ⟨C * v.wF i ^ m, mul_nonneg hC (pow_nonneg (w0 i) m), fun p => k (i, p.2.2.1, p.2.2.2.1)⟩
  · obtain ⟨C, hC, k⟩ := hm K
    refine ⟨C, hC, fun p hp => (k (p.1, p.2.2.2.2, p.2.1)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (w0 _) ((nr p hp).trans (le_mul_of_one_le_right (by linarith) ?_)) m)
        hC)⟩
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_dd _ _) (one_le_dd _ _))
      (one_le_mul_of_one_le_of_one_le (one_le_dd _ _) (one_le_dd _ _))
  · have f1 := fac2 (one_le_dd (pF i) (pF p.2.2.1)) (one_le_dd (pF i) (pG p.2.2.2.1))
    have f2 := fac2 (one_le_dd (pF p.1) (pF p.2.2.2.2)) (one_le_dd (pF p.1) (pG p.2.1))
    have g1 := one_le_mul_of_one_le_of_one_le (one_le_dd (pF i) (pF p.2.2.1)) (one_le_dd (pF i) (pG p.2.2.2.1))
    have g2 := one_le_mul_of_one_le_of_one_le (one_le_dd (pF p.1) (pF p.2.2.2.2)) (one_le_dd (pF p.1) (pG p.2.1))
    have := five_le hc g1 g2 (w0 p.2.2.1) (g0 p.2.2.2.1) (w0 p.1) (w0 p.2.2.2.2) (g0 p.2.1)
      ((h.FF i _).trans (mul_le_mul hwc f1.1 (d0 _ _) (by linarith)))
      ((h.FG i _).trans (mul_le_mul hwc f1.2 (d0 _ _) (by linarith)))
      ((nr p hp).trans (le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le g1 g2)))
      ((h.FF _ _).trans (mul_le_mul_of_nonneg_left f2.1 (w0 _)))
      ((h.FG _ _).trans (mul_le_mul_of_nonneg_left f2.2 (w0 _)))
    exact (le_of_eq (by ring)).trans this

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow
variable {N : ℕ} {S A B C D : Type}

/-- The transformation of one colour index. -/
def tw (X : Lie N) (u : Pt ℤ) (y : Dir → ℝ) (F : LieIdx N → T3) (r : LieIdx N) : T3 := ∑ a, eM X u y a r * F a

theorem tw_comm (X : Lie N) (u : Pt ℤ) (y z : Dir → ℝ) (F : LieIdx N → LieIdx N → T3) (r r' : LieIdx N) :
    tw X u y (fun a => tw X u z (fun b => F a b) r') r = tw X u z (fun b => tw X u y (fun a => F a b) r) r' := by
  unfold tw
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

theorem tw_orth (X : Lie N) (u : Pt ℤ) (y : Dir → ℝ) (F : LieIdx N → T3) (r : LieIdx N) :
    ∑ a, eM X u y r a * tw X u y F a = F r := by
  unfold tw
  have e : ∀ c, ∑ a, eM X u y r a * eM X u y c a = if r = c then 1 else 0 := fun c => by
    have := congrFun (congrFun (eM_mul_transpose X u y) r) c
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Covariance of a vertex with one label. -/
def C1 (X : Lie N) (dA : SiteData A) (f : A × LieIdx N → T3) : Prop := ∀ u s r, f (dA.shift u s, r) =
  tw X u (dA.pos s) (fun a => f (s, a)) r

/-- Covariance of a vertex with two labels. -/
def C2 (X : Lie N) (dA : SiteData A) (dB : SiteData B) (f : A × LieIdx N → B × LieIdx N → T3) : Prop :=
  ∀ u s s' r r', f (dA.shift u s, r) (dB.shift u s', r') =
    tw X u (dA.pos s) (fun a => tw X u (dB.pos s') (fun b => f (s, a) (s', b)) r') r

/-- Covariance of a vertex with three labels. -/
def C3 (X : Lie N) (dA : SiteData A) (dB : SiteData B) (dC : SiteData C)
    (f : A × LieIdx N → B × LieIdx N → C × LieIdx N → T3) : Prop :=
  ∀ u s s' s'' r r' r'', f (dA.shift u s, r) (dB.shift u s', r') (dC.shift u s'', r'') =
    tw X u (dA.pos s) (fun a => tw X u (dB.pos s') (fun b => tw X u (dC.pos s'') (fun c => f (s, a) (s', b) (s'', c)) r'') r') r

/-- Covariance of a vertex with four labels. -/
def C4 (X : Lie N) (dA : SiteData A) (dB : SiteData B) (dC : SiteData C) (dD : SiteData D)
    (f : A × LieIdx N → B × LieIdx N → C × LieIdx N → D × LieIdx N → T3) : Prop :=
  ∀ u s s' s'' s3 r r' r'' r3, f (dA.shift u s, r) (dB.shift u s', r') (dC.shift u s'', r'') (dD.shift u s3, r3) =
    tw X u (dA.pos s) (fun a => tw X u (dB.pos s') (fun b => tw X u (dC.pos s'') (fun c => tw X u (dD.pos s3)
      (fun d => f (s, a) (s', b) (s'', c) (s3, d)) r3) r'') r') r

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.C3

open YMFlow
variable {N : ℕ} {S A B C D : Type}
variable {X : Lie N} {dA : SiteData A} {dB : SiteData B} {dC : SiteData C} {dD : SiteData D}

theorem sw12 {f : A × LieIdx N → B × LieIdx N → C × LieIdx N → T3} (h : C3 X dA dB dC f) :
    C3 X dB dA dC fun b a c => f a b c := fun u s s' s'' r r' r'' =>
  (h u s' s s'' r' r r'').trans (tw_comm _ _ _ _ _ _ _)

theorem sw23 {f : A × LieIdx N → B × LieIdx N → C × LieIdx N → T3} (h : C3 X dA dB dC f) :
    C3 X dA dC dB fun a c b => f a b c := fun u s s' s'' r r' r'' =>
  (h u s s'' s' r r'' r').trans <| congrArg (fun F => tw X u (dA.pos s) F r) (funext fun _ => tw_comm _ _ _ _ _ _ _)

end YMFlow.Lib.Ward.C3

namespace YMFlow.Lib.Ward.C4

open YMFlow
variable {N : ℕ} {S A B C D : Type}
variable {X : Lie N} {dA : SiteData A} {dB : SiteData B} {dC : SiteData C} {dD : SiteData D}

theorem sw12 {f : A × LieIdx N → B × LieIdx N → C × LieIdx N → D × LieIdx N → T3} (h : C4 X dA dB dC dD f) :
    C4 X dB dA dC dD fun b a c d => f a b c d := fun u s s' s'' s3 r r' r'' r3 =>
  (h u s' s s'' s3 r' r r'' r3).trans (tw_comm _ _ _ _ _ _ _)

theorem sw23 {f : A × LieIdx N → B × LieIdx N → C × LieIdx N → D × LieIdx N → T3} (h : C4 X dA dB dC dD f) :
    C4 X dA dC dB dD fun a c b d => f a b c d := fun u s s' s'' s3 r r' r'' r3 =>
  (h u s s'' s' s3 r r'' r' r3).trans <| congrArg (fun F => tw X u (dA.pos s) F r) (funext fun _ => tw_comm _ _ _ _ _ _ _)

theorem sw34 {f : A × LieIdx N → B × LieIdx N → C × LieIdx N → D × LieIdx N → T3} (h : C4 X dA dB dC dD f) :
    C4 X dA dB dD dC fun a b d c => f a b c d := fun u s s' s'' s3 r r' r'' r3 =>
  (h u s s' s3 s'' r r' r3 r'').trans <| congrArg (fun F => tw X u (dA.pos s) F r) (funext fun _ => congrArg (fun F => tw X u (dB.pos s') F r')
    (funext fun _ => tw_comm _ _ _ _ _ _ _))

end YMFlow.Lib.Ward.C4

namespace YMFlow.Lib.Ward.C1

open YMFlow
variable {N : ℕ} {S A B C D : Type}
variable {X : Lie N} {dA : SiteData A} {dB : SiteData B} {dC : SiteData C} {dD : SiteData D}

theorem act {f : A × LieIdx N → T3} (h : C1 X dA f) (u : Pt ℤ) (i : A × LieIdx N) :
    YMFlow.Lib.Ward.act (Um (dA.shift u) (Rm X dA u)) (Us (dA.shift u)) f i = f i := by
  rw [act_Um]
  exact (Finset.sum_congr rfl fun a _ => congrArg _ (h u i.1 a)).trans (tw_orth X u _ _ _)

end YMFlow.Lib.Ward.C1

namespace YMFlow.Lib.Ward.C2

open YMFlow
variable {N : ℕ} {S A B C D : Type}
variable {X : Lie N} {dA : SiteData A} {dB : SiteData B} {dC : SiteData C} {dD : SiteData D}

/-- The covariance in the form of an intertwining relation. -/
theorem itw' {f' f : A × LieIdx N → B × LieIdx N → T3} {u : Pt ℤ} (hb : Function.Bijective (dA.shift u))
    (h : ∀ s s' r r', f' (dA.shift u s, r) (dB.shift u s', r') =
      tw X u (dA.pos s) (fun a => tw X u (dB.pos s') (fun b => f (s, a) (s', b)) r') r) :
    Itw (Um (dA.shift u) (Rm X dA u)) (Um (dB.shift u) (Rm X dB u)) f' f := by
  refine itw_of_blk hb fun s s' => ?_
  funext r c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  calc ∑ r', blk f' (dA.shift u s) (dB.shift u s') r r' * Rm X dB u s' r' c
      = ∑ r', eM X u (dB.pos s') c r' * tw X u (dB.pos s') (fun b => tw X u (dA.pos s) (fun a => f (s, a) (s', b)) r) r' :=
        Finset.sum_congr rfl fun r' _ => by
          rw [← tw_comm]
          show f' (dA.shift u s, r) (dB.shift u s', r') * eM X u (dB.pos s') c r' = _
          rw [h, mul_comm]
    _ = tw X u (dA.pos s) (fun a => f (s, a) (s', c)) r := tw_orth X u _ _ _
    _ = _ := rfl

theorem itw {f : A × LieIdx N → B × LieIdx N → T3} (h : C2 X dA dB f) {u : Pt ℤ} (hb : Function.Bijective (dA.shift u)) :
    Itw (Um (dA.shift u) (Rm X dA u)) (Um (dB.shift u) (Rm X dB u)) f f := C2.itw' hb (h u)

end YMFlow.Lib.Ward.C2

namespace YMFlow.Lib.Ward.C3

open YMFlow
variable {N : ℕ} {S A B C D : Type}
variable {X : Lie N} {dA : SiteData A} {dB : SiteData B} {dC : SiteData C} {dD : SiteData D}

theorem itw {f : A × LieIdx N → B × LieIdx N → C × LieIdx N → T3} (h : C3 X dA dB dC f) {u : Pt ℤ}
    (hb : Function.Bijective (dB.shift u)) (i : A × LieIdx N) :
    Itw (Um (dB.shift u) (Rm X dB u)) (Um (dC.shift u) (Rm X dC u)) (cc (Um (dA.shift u) (Rm X dA u)) (Us (dA.shift u)) f i)
      (f i) := by
  refine C2.itw' hb fun s s' r r' => ?_
  show act (Um (dA.shift u) (Rm X dA u)) (Us (dA.shift u)) (fun i => f i (dB.shift u s, r) (dC.shift u s', r')) i = _
  rw [act_Um]
  exact (Finset.sum_congr rfl fun a _ => congrArg _ (h u i.1 s s' a r r')).trans (tw_orth X u _ _ _)

end YMFlow.Lib.Ward.C3

namespace YMFlow.Lib.Ward.C4

open YMFlow
variable {N : ℕ} {S A B C D : Type}
variable {X : Lie N} {dA : SiteData A} {dB : SiteData B} {dC : SiteData C} {dD : SiteData D}

theorem itw {f : A × LieIdx N → B × LieIdx N → C × LieIdx N → D × LieIdx N → T3} (h : C4 X dA dB dC dD f) {u : Pt ℤ}
    (hb : Function.Bijective (dC.shift u)) (i : A × LieIdx N) (j : B × LieIdx N) :
    Itw (Um (dC.shift u) (Rm X dC u)) (Um (dD.shift u) (Rm X dD u)) (cc (Um (dA.shift u) (Rm X dA u)) (Us (dA.shift u))
      (fun i => cc (Um (dB.shift u) (Rm X dB u)) (Us (dB.shift u)) (f i) j) i) (f i j) := by
  refine C2.itw' hb fun s s' r r' => ?_
  show act (Um (dA.shift u) (Rm X dA u)) (Us (dA.shift u)) (fun i => act (Um (dB.shift u) (Rm X dB u)) (Us (dB.shift u))
    (fun j => f i j (dC.shift u s, r) (dD.shift u s', r')) j) i = _
  simp only [act_Um]
  have e : ∀ a, ∑ b, Rm X dB u j.1 b j.2 * f (dA.shift u i.1, a) (dB.shift u j.1, b) (dC.shift u s, r) (dD.shift u s', r') =
      tw X u (dA.pos i.1) (fun a => tw X u (dC.pos s) (fun c => tw X u (dD.pos s') (fun d => f (i.1, a) j (s, c) (s', d)) r') r) a :=
    fun a => by
      rw [Finset.sum_congr rfl fun b _ => congrArg (Rm X dB u j.1 b j.2 * ·) ((h u i.1 j.1 s s' a b r r').trans (tw_comm _ _ _ _ _ _ _))]
      exact tw_orth X u (dB.pos j.1) _ j.2
  simp only [e]
  exact tw_orth X u (dA.pos i.1) _ i.2

end YMFlow.Lib.Ward.C4

namespace YMFlow.Lib.Ward.C2

open YMFlow
variable {N : ℕ} {S A B C D : Type}
variable {X : Lie N} {dA : SiteData A} {dB : SiteData B} {dC : SiteData C} {dD : SiteData D}

theorem act {f : A × LieIdx N → B × LieIdx N → T3} (h : C2 X dA dB f) (u : Pt ℤ) (i : A × LieIdx N) (j : B × LieIdx N) :
    YMFlow.Lib.Ward.act (Um (dA.shift u) (Rm X dA u)) (Us (dA.shift u)) (fun i => YMFlow.Lib.Ward.act (Um (dB.shift u) (Rm X dB u)) (Us (dB.shift u)) (f i) j) i =
      f i j := by
  simp only [act_Um]
  have e : ∀ a, ∑ b, Rm X dB u j.1 b j.2 * f (dA.shift u i.1, a) (dB.shift u j.1, b) =
      tw X u (dA.pos i.1) (fun a => f (i.1, a) j) a := fun a => by
    rw [Finset.sum_congr rfl fun b _ => congrArg (Rm X dB u j.1 b j.2 * ·) ((h u i.1 j.1 a b).trans (tw_comm _ _ _ _ _ _ _))]
    exact tw_orth X u (dB.pos j.1) _ j.2
  simp only [e]
  exact tw_orth X u (dA.pos i.1) _ i.2

end YMFlow.Lib.Ward.C2

namespace YMFlow.Lib.Ward

open YMFlow
variable {N : ℕ} {S A B C D : Type}

/-- The covariance of all vertices of a bundle. -/
structure CvOk (X : Lie N) (dF : SiteData A) (dG : SiteData B) (v : VD (A × LieIdx N) (B × LieIdx N)) : Prop where
  K : C2 X dF dF v.K
  D : C2 X dF dG v.D
  S : C3 X dF dF dF v.S
  V4 : C4 X dF dF dF dF v.V4
  D1 : C3 X dF dF dG v.D1
  D2 : C4 X dF dF dF dG v.D2
  W1 : C1 X dF v.W1
  W2 : C2 X dF dF v.W2

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.CvOk

open YMFlow
variable {N : ℕ} {S A B C D : Type}

/-- **The covariance of the bundle.** -/
theorem cov {X : Lie N} {dF : SiteData A} {dG : SiteData B} {v : VD (A × LieIdx N) (B × LieIdx N)} (h : CvOk X dF dG v)
    (sF : SOk dF) (sG : SOk dG) (wF : v.wF = wS dF) (wG : v.wG = wS dG) (hF : IsWt v.wF) (hG : IsWt v.wG) (u : Pt ℤ) :
    v.Cov (Um (dF.shift u) (Rm X dF u)) (Us (dF.shift u)) (Um (dG.shift u) (Rm X dG u)) (Us (dG.shift u)) where
  hU := by rw [wF] at hF ⊢; exact sF.ort hF X u
  hV := by rw [wG] at hG ⊢; exact sG.ort hG X u
  K := h.K.itw (sF.bij u)
  D := h.D.itw (sF.bij u)
  S := h.S.itw (sF.bij u)
  V4 := h.V4.itw (sF.bij u)
  E := h.D1.itw (sF.bij u)
  B := h.D1.sw23.sw12.sw23.itw (sF.bij u)
  H := h.D1.sw12.itw (sF.bij u)
  E2 := h.D2.itw (sF.bij u)
  DD2 := h.D2.sw23.sw12.sw34.sw23.itw (sF.bij u)
  W1 := h.W1.act u
  W2 := h.W2.act u

end YMFlow.Lib.Ward.CvOk

namespace YMFlow.Lib.Ward

/-- `F³` as functions. -/
def f3E (F : Type) : (Fin 3 → F) ≃ F × F × F where
  toFun p := (p 0, p 1, p 2)
  invFun q := ![q.1, q.2.1, q.2.2]
  left_inv p := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- The estimate of a graph with one vertex with three free labels. -/
theorem core_one {T : Type} {W D : T → ℝ} (hW : IsWt W) {f V : T → T3} {A c : ℝ} {k : ℕ} (hA : 0 ≤ A) (hc : 1 ≤ c)
    (h1 : ∀ t, 1 ≤ D t) (hf : ∀ t, n3 (f t) ≤ n3 (V t) * (A * W t ^ k))
    (hV : ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, n3 (V t) * D t ^ K ≤ C) (hWb : ∀ t, W t ≤ (c * D t) ^ 3) : Sm f := by
  obtain ⟨C, hC, h2⟩ := hV (3 * (k + 6))
  refine (hW.sm_of (C := A * c ^ (3 * (k + 6)) * C) fun t => ?_).1
  have w := hW.pos t
  have d := h1 t
  have n := n3_nonneg (V t)
  calc n3 (f t) * W t ^ 6 ≤ n3 (V t) * (A * W t ^ k) * W t ^ 6 := mul_le_mul_of_nonneg_right (hf t) (by positivity)
    _ = n3 (V t) * A * W t ^ (k + 6) := by ring
    _ ≤ n3 (V t) * A * ((c * D t) ^ 3) ^ (k + 6) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w.le (hWb t) _) (by positivity)
    _ = A * c ^ (3 * (k + 6)) * (n3 (V t) * D t ^ (3 * (k + 6))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2 t) (by positivity)

theorem three_le {c D w0 w1 w2 : ℝ} (p1 : 0 ≤ w1) (p2 : 0 ≤ w2) (hE : 0 ≤ c * D)
    (k0 : w0 ≤ c * D) (k1 : w1 ≤ c * D) (k2 : w2 ≤ c * D) : w0 * (w1 * w2) ≤ (c * D) ^ 3 := by
  calc w0 * (w1 * w2) ≤ c * D * (c * D * (c * D)) := mul_le_mul k0 (mul_le_mul k1 k2 p2 hE) (by positivity) hE
    _ = _ := by ring

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {F Gp : Type} {v : VD F Gp} {pF : F → Dir → ℝ} {pG : Gp → Dir → ℝ} {G : F → F → T3} {Nk : Gp → F → T3}

theorem quart_sm (h : Str v pF pG) (hF : IsWt v.wF) (hG : GG v.wF v.wF G) (i : F) :
    Sm fun p : F × F × F => v.V4 i p.1 p.2.1 p.2.2 * G i p.1 * G p.2.1 p.2.2 := by
  obtain ⟨kg, Cg, hCg, hg⟩ := hG
  obtain ⟨m, hm⟩ := h.V4
  have w0 : ∀ j, 0 ≤ v.wF j := fun j => zero_le_one.trans (h.F1 j)
  have f := fun p : F × F × F => fac3 (one_le_dd (pF i) (pF p.1)) (one_le_dd (pF i) (pF p.2.1)) (one_le_dd (pF i) (pF p.2.2))
  have o := fun p : F × F × F => one_le_mul3 (one_le_dd (pF i) (pF p.1)) (one_le_dd (pF i) (pF p.2.1))
    (one_le_dd (pF i) (pF p.2.2))
  refine core_one (W := fun p => v.wF p.1 * (v.wF p.2.1 * v.wF p.2.2))
    (D := fun p => dd (pF i) (pF p.1) * dd (pF i) (pF p.2.1) * dd (pF i) (pF p.2.2))
    (V := fun p => v.V4 i p.1 p.2.1 p.2.2) (A := Cg ^ 2 * v.wF i ^ kg) (c := v.wF i) (k := kg)
    (hF.prod (hF.prod hF)) (by have := w0 i; positivity) (h.F1 i) o (fun p => ?_) (fun K => ?_) fun p =>
      three_le (w0 _) (w0 _) (mul_nonneg (w0 i) (by linarith [o p])) (le_up (h.FF i _) (w0 i) (f p).1)
        (le_up (h.FF i _) (w0 i) (f p).2.1) (le_up (h.FF i _) (w0 i) (f p).2.2.1)
  · calc _ ≤ n3 (v.V4 i p.1 p.2.1 p.2.2) * n3 (G i p.1) * n3 (G p.2.1 p.2.2) :=
          (n3_mul_le _ _).trans (mul_le_mul_of_nonneg_right (n3_mul_le _ _) (n3_nonneg _))
      _ = n3 (v.V4 i p.1 p.2.1 p.2.2) * (n3 (G i p.1) * n3 (G p.2.1 p.2.2)) := mul_assoc _ _ _
      _ ≤ n3 (v.V4 i p.1 p.2.1 p.2.2) * (Cg * (v.wF i ^ kg * v.wF p.1 ^ kg) * (Cg * (v.wF p.2.1 ^ kg * v.wF p.2.2 ^ kg))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hg _ _) (hg _ _) (n3_nonneg _) ((n3_nonneg _).trans (hg _ _)))
            (n3_nonneg _)
      _ = _ := by ring
  · obtain ⟨C, hC, k⟩ := hm K
    exact ⟨C * v.wF i ^ m, mul_nonneg hC (pow_nonneg (w0 i) m), fun p => k (i, p.1, p.2.1, p.2.2)⟩

theorem ghost2_sm (h : Str v pF pG) (hF : IsWt v.wF) (hGp : IsWt v.wG) (hG : GG v.wF v.wF G) (hN : GG v.wG v.wF Nk)
    (i : F) : Sm fun p : F × Gp × F => Nk p.2.1 p.2.2 * v.D2 i p.1 p.2.2 p.2.1 * G i p.1 := by
  obtain ⟨kg, Cg, hCg, hg⟩ := hG
  obtain ⟨kn, Cn, hCn, hn⟩ := hN
  obtain ⟨m, hm⟩ := h.D2
  have w0 : ∀ j, 0 ≤ v.wF j := fun j => zero_le_one.trans (h.F1 j)
  have g0 : ∀ j, 0 ≤ v.wG j := fun j => zero_le_one.trans (h.G1 j)
  have f := fun p : F × Gp × F => fac3 (one_le_dd (pF i) (pF p.1)) (one_le_dd (pF i) (pF p.2.2)) (one_le_dd (pF i) (pG p.2.1))
  have o := fun p : F × Gp × F => one_le_mul3 (one_le_dd (pF i) (pF p.1)) (one_le_dd (pF i) (pF p.2.2))
    (one_le_dd (pF i) (pG p.2.1))
  refine core_one (W := fun p => v.wF p.1 * (v.wG p.2.1 * v.wF p.2.2))
    (D := fun p => dd (pF i) (pF p.1) * dd (pF i) (pF p.2.2) * dd (pF i) (pG p.2.1))
    (V := fun p => v.D2 i p.1 p.2.2 p.2.1) (A := Cg * Cn * v.wF i ^ kg) (c := v.wF i) (k := kg + kn)
    (hF.prod (hGp.prod hF)) (by have := w0 i; positivity) (h.F1 i) o (fun p => ?_) (fun K => ?_) fun p =>
      three_le (g0 _) (w0 _) (mul_nonneg (w0 i) (by linarith [o p])) (le_up (h.FF i _) (w0 i) (f p).1)
        (le_up (h.FG i _) (w0 i) (f p).2.2.1) (le_up (h.FF i _) (w0 i) (f p).2.1)
  · have a1 := h.F1 p.1
    have a2 := h.G1 p.2.1
    have a3 := h.F1 p.2.2
    have u : v.wF p.1 ^ kg * (v.wG p.2.1 ^ kn * v.wF p.2.2 ^ kn) ≤ (v.wF p.1 * (v.wG p.2.1 * v.wF p.2.2)) ^ (kg + kn) := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ a1 (by omega)) (mul_le_mul (pow_le_pow_right₀ a2 (by omega))
        (pow_le_pow_right₀ a3 (by omega)) (by positivity) (by positivity)) (by positivity) (by positivity)
    have wi := w0 i
    calc _ ≤ n3 (Nk p.2.1 p.2.2) * n3 (v.D2 i p.1 p.2.2 p.2.1) * n3 (G i p.1) :=
          (n3_mul_le _ _).trans (mul_le_mul_of_nonneg_right (n3_mul_le _ _) (n3_nonneg _))
      _ = n3 (v.D2 i p.1 p.2.2 p.2.1) * (n3 (Nk p.2.1 p.2.2) * n3 (G i p.1)) := by ring
      _ ≤ n3 (v.D2 i p.1 p.2.2 p.2.1) *
            (Cn * (v.wG p.2.1 ^ kn * v.wF p.2.2 ^ kn) * (Cg * (v.wF i ^ kg * v.wF p.1 ^ kg))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hn _ _) (hg _ _) (n3_nonneg _) ((n3_nonneg _).trans (hn _ _)))
            (n3_nonneg _)
      _ = n3 (v.D2 i p.1 p.2.2 p.2.1) * (Cg * Cn * v.wF i ^ kg *
            (v.wF p.1 ^ kg * (v.wG p.2.1 ^ kn * v.wF p.2.2 ^ kn))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u (by positivity)) (n3_nonneg _)
  · obtain ⟨C, hC, k⟩ := hm K
    exact ⟨C * v.wF i ^ m, mul_nonneg hC (pow_nonneg (w0 i) m), fun p => k (i, p.1, p.2.2, p.2.1)⟩

theorem w2_sm (h : Str v pF pG) (hF : IsWt v.wF) (hG : GG v.wF v.wF G) (i : F) :
    Sm fun j => v.W2 i j * G j i :=
  sm_vd_vg hF ((ll_of_dec h.W2 (fun _ _ => one_le_dd _ _) h.F1 h.F1 h.FF h.FF').row hF i) (hG.col hF i)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

/-- **All sums of `ℱ_R` and of the tadpole converge absolutely.** -/
theorem absConv_of {F Gp C CG : Type} [Fintype C] {S : LoopSpace F Gp C CG} {wF : F → ℝ} {wG : Gp → ℝ}
    {supp : Gp → Finset F} {CC : Gp → Gp → Gp → T3} {pG : Gp → Dir → ℝ} {G : Fin 3 → F → F → ℝ}
    {Nk : Fin 3 → Gp → F → ℝ} (ho : (VD.ofS S wF wG supp CC).Ok) (h : Str (VD.ofS S wF wG supp CC) S.pos pG)
    (hG : GG wF wF (tl G)) (hN : GG wG wF (tl Nk)) {ψ : (Dir → ℝ) → ℝ} {R : ℝ} (hψ : IsCut ψ R) :
    S.AbsConv G Nk ψ := by
  have hF := ho.hF
  have hGp := ho.hG
  refine ⟨fun n => ⟨?_, ?_⟩, fun n => ⟨fun i => ⟨abs_of_sm (tadG_sm ho hG i) fun p => T3.coefProd_two _ _ n,
    abs_of_sm (tadN_sm ho hN i) fun p => T3.coefProd_two _ _ n⟩, ?_, ?_, ?_⟩⟩
  · refine abs_of_sm (n := n) (sm_fin_prod (f := fun p : C × (Fin 5 → F) =>
      ψ ((1 / 3 : ℝ) • (S.pos (S.cell p.1) + S.pos (p.2 0) + S.pos (p.2 1)) -
        (1 / 3 : ℝ) • (S.pos (p.2 2) + S.pos (p.2 3) + S.pos (p.2 4))) •
        ((VD.ofS S wF wG supp CC).S (S.cell p.1) (p.2 0) (p.2 1) * (VD.ofS S wF wG supp CC).S (p.2 2) (p.2 3) (p.2 4) *
          tl G (S.cell p.1) (p.2 2) * tl G (p.2 0) (p.2 3) * tl G (p.2 1) (p.2 4)))
      fun c => cubic_sm h hF hG hψ (S.cell c)) fun p => ?_
    show _ * coefProd _ _ = _
    rw [T3.coefProd_five]
    rfl
  · refine abs_of_sm (n := n) (sm_fin_prod (f := fun p : C × F × Gp × F × Gp × F =>
      ψ (S.pos (S.cell p.1) - S.pos p.2.1) • (tl Nk p.2.2.1 p.2.2.2.1 *
        (VD.ofS S wF wG supp CC).D1 (S.cell p.1) p.2.2.2.1 p.2.2.2.2.1 * tl Nk p.2.2.2.2.1 p.2.2.2.2.2 *
        (VD.ofS S wF wG supp CC).D1 p.2.1 p.2.2.2.2.2 p.2.2.1 * tl G (S.cell p.1) p.2.1))
      fun c => ghost_sm h hF hGp hG hN hψ (S.cell c)) fun p => ?_
    show _ * coefProd _ _ = _
    rw [T3.coefProd_five]
    rfl
  · exact abs_of_sm (sm_fin_prod (f := fun p : C × F => (VD.ofS S wF wG supp CC).W2 (S.cell p.1) p.2 *
      tl G p.2 (S.cell p.1)) fun c => w2_sm h hF hG (S.cell c)) fun p => T3.coefProd_two _ _ n
  · exact abs_of_sm (sm_fin_prod (f := fun p : C × (Fin 3 → F) =>
      (VD.ofS S wF wG supp CC).V4 (S.cell p.1) (p.2 0) (p.2 1) (p.2 2) * tl G (S.cell p.1) (p.2 0) *
        tl G (p.2 1) (p.2 2)) fun c => Sm.comp_inj (f := fun q : F × F × F =>
          (VD.ofS S wF wG supp CC).V4 (S.cell c) q.1 q.2.1 q.2.2 * tl G (S.cell c) q.1 * tl G q.2.1 q.2.2)
          (g := f3E F) (quart_sm h hF hG (S.cell c)) (f3E F).injective) fun p => T3.coefProd_three _ _ _ n
  · exact abs_of_sm (sm_fin_prod (f := fun p : C × F × Gp × F => tl Nk p.2.2.1 p.2.2.2 *
      (VD.ofS S wF wG supp CC).D2 (S.cell p.1) p.2.1 p.2.2.2 p.2.2.1 * tl G (S.cell p.1) p.2.1)
      fun c => ghost2_sm h hF hGp hG hN (S.cell c)) fun p => T3.coefProd_three _ _ _ n

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow
variable {N : ℕ} {S A B C D C0 : Type}

/-- The step from the cell to all labels. -/
theorem dec_step {α T : Type} [Fintype T] {x : α → T3} {D w0 : α → ℝ} (k : ℕ) (base : α → T → α) {c : ℝ} (hc0 : 0 ≤ c)
    (hD1 : ∀ a, 1 ≤ D a) (hw : ∀ a, 1 ≤ w0 a)
    (h1 : ∀ a, n3 (x a) ≤ (c * w0 a ^ 2 * D a ^ 2) ^ k * ∑ τ, n3 (x (base a τ))) (hD : ∀ a τ, D (base a τ) = D a)
    (hc : ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a τ, n3 (x (base a τ)) * D (base a τ) ^ K ≤ C) : Dec x D w0 := by
  refine ⟨2 * k, fun K => ?_⟩
  obtain ⟨C, hC, h2⟩ := hc (K + 2 * k)
  refine ⟨c ^ k * (Fintype.card T * C), by positivity, fun a => ?_⟩
  have d := hD1 a
  have w := hw a
  have s : (∑ τ, n3 (x (base a τ))) * D a ^ (K + 2 * k) ≤ Fintype.card T * C := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun τ _ => (by have := h2 a τ; rwa [hD] at this : _ ≤ C)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  calc n3 (x a) * D a ^ K ≤ ((c * w0 a ^ 2 * D a ^ 2) ^ k * ∑ τ, n3 (x (base a τ))) * D a ^ K :=
        mul_le_mul_of_nonneg_right (h1 a) (by positivity)
    _ = c ^ k * w0 a ^ (2 * k) * ((∑ τ, n3 (x (base a τ))) * D a ^ (K + 2 * k)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
    _ ≤ c ^ k * w0 a ^ (2 * k) * (Fintype.card T * C) := mul_le_mul_of_nonneg_left s (by positivity)
    _ = _ := by ring

theorem n3_tw (X : Lie N) (u : Pt ℤ) (y : Dir → ℝ) (F : LieIdx N → T3) (r : LieIdx N) {E : ℝ}
    (h : 3 * (1 + |(u 0 : ℝ)|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) * (1 + enorm4 y) ^ 2 ≤ E) : n3 (tw X u y F r) ≤ E * ∑ a, n3 (F a) := by
  unfold tw
  refine (n3_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => (n3_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ((n3_eM_le X u y a r).trans h) (n3_nonneg _))

/-- A finite set of sites whose translates are all sites. -/
def Cel (dS : SiteData S) (c0 : C0 → S) : Prop := ∀ s, ∃ u p, dS.shift u (c0 p) = s

theorem dd_shift (x y z : Dir → ℝ) : dd (x + z) (y + z) = dd x y := by
  unfold dd; rw [add_sub_add_right_eq_sub]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow
variable {N : ℕ} {S A B C D C0 : Type}
variable {X : Lie N} {dA : SiteData A} {dB : SiteData B} {dC : SiteData C} {dD : SiteData D} [Finite C0] {c0 : C0 → A}

/-- The bound of the positions of the cell. -/
theorem exists_posBound (dA : SiteData A) (c0 : C0 → A) : ∃ P : ℝ, 0 ≤ P ∧ ∀ p, enorm4 (dA.pos (c0 p)) ≤ P := by
  cases nonempty_fintype C0
  exact ⟨∑ p, enorm4 (dA.pos (c0 p)), Finset.sum_nonneg fun p _ => YMFlow.Lib.Misc.enorm4_nonneg _,
    fun p => Finset.single_le_sum (f := fun p => enorm4 (dA.pos (c0 p))) (fun p _ => YMFlow.Lib.Misc.enorm4_nonneg _) (Finset.mem_univ p)⟩

/-- The bound of one phase: first label `s = u + c₀`, the other label `s' = u + s₀'`. -/
theorem phase_le {P : ℝ} (hP : 0 ≤ P) {u : Pt ℤ} {x0 y0 : Dir → ℝ} (hx : enorm4 x0 ≤ P) {Dt : ℝ} (hD : dd x0 y0 ≤ Dt) :
    3 * (1 + |(u 0 : ℝ)|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) * (1 + enorm4 y0) ^ 2 ≤
      3 * YMFlow.Lib.Taylor.cA (adMat X) * (1 + P) ^ 4 * (1 + enorm4 (x0 + ptR u)) ^ 2 * Dt ^ 2 := by
  have hc := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  have e0 := YMFlow.Lib.Misc.enorm4_nonneg x0
  have e1 := YMFlow.Lib.Misc.enorm4_nonneg (x0 + ptR u)
  have hd := one_le_dd x0 y0
  have h1 : 1 + |(u 0 : ℝ)| ≤ (1 + P) * (1 + enorm4 (x0 + ptR u)) := by
    have a : |(u 0 : ℝ)| ≤ enorm4 (ptR u) := YMFlow.Lib.Misc.abs_le_enorm4 (ptR u) 0
    have b := YMFlow.Lib.Taylor.enorm4_add_le (x0 + ptR u) (-x0)
    rw [YMFlow.Lib.Taylor.enorm4_neg, add_neg_cancel_comm] at b
    nlinarith [mul_nonneg hP e1]
  have h2 : 1 + enorm4 y0 ≤ (1 + P) * Dt :=
    (w_le_dd x0 y0).trans (mul_le_mul (by linarith) hD (by linarith) (by linarith))
  have y := YMFlow.Lib.Misc.enorm4_nonneg y0
  have a1 := pow_le_pow_left₀ (by positivity) h1 2
  have a2 := pow_le_pow_left₀ (by positivity) h2 2
  calc 3 * (1 + |(u 0 : ℝ)|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) * (1 + enorm4 y0) ^ 2
      = 3 * YMFlow.Lib.Taylor.cA (adMat X) * ((1 + |(u 0 : ℝ)|) ^ 2 * (1 + enorm4 y0) ^ 2) := by ring
    _ ≤ 3 * YMFlow.Lib.Taylor.cA (adMat X) * (((1 + P) * (1 + enorm4 (x0 + ptR u))) ^ 2 * ((1 + P) * Dt) ^ 2) := by gcongr
    _ = _ := by ring

end YMFlow.Lib.Ward
