module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Step
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep09
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.SUChart.SUChart10
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Series.Series06
public import YMFlow.Lib.Series.Series09
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor18
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Taylor.Taylor28
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.Taylor.Taylor30

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CriticalField.Lq`
- `YMFlow.M2.Proofs.CriticalField.QD`
- `YMFlow.M2.Proofs.CriticalField.QD2`
- `YMFlow.M2.Proofs.CriticalField.QQ`
- `YMFlow.M2.Proofs.CriticalField.Stat`
- `YMFlow.M2.Proofs.CriticalField.Exact`
- `YMFlow.M2.Proofs.TorusMoment.SbarW`
- `YMFlow.M2.Proofs.JetForm.Coeff`
- `YMFlow.M2.Proofs.LaplaceRadius.QHess`
- `YMFlow.M2.Proofs.LaplaceAsymp.Hess0`
- `YMFlow.M2.Proofs.BypartsP.TermRho`
- `YMFlow.M2.Proofs.JetForm.Value`
- `YMFlow.M2.Proofs.CovOps.HessZ`
- `YMFlow.M2.Proofs.CriticalField.Wsum`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Topology Matrix.Norms.Frobenius
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem tendsto_Mq (K : Construction N ε) (i : Dir) (A : Lie N) {L : YMFlow.Lib.SUChart.Mat N → Lie N}
    (hL : ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M) (hLc : ContDiff ℝ 1 L) (hq1 : K.q i 1 = 1) :
    Tendsto (Mq K i A L) (𝓝 0) (𝓝 1) := by
  have h := (contDiffAt_Mq K i A hL hLc).continuousAt (n := 1)
  rw [ContinuousAt, Mq_zero K i A hL hq1] at h
  exact h

/-- **`Lq` is smooth near `0`.** -/
theorem contDiffAt_Lq (K : Construction N ε) (i : Dir) (A : Lie N) (hq1 : K.q i 1 = 1) (k : ℕ) :
    ContDiffAt ℝ k (Lq K i A) 0 := by
  obtain ⟨L, hLc, hL⟩ := exists_lgk (N := N) (k + 1)
  have hLc1 : ContDiff ℝ 1 L := hLc.of_le (by exact_mod_cast Nat.le_add_left 1 k)
  have heq : Lq K i A =ᶠ[𝓝 0] YMFlow.Lib.SUChart.lg N ∘ Mq K i A L := by
    filter_upwards [q_near K i A hL, (tendsto_Mq K i A hL hLc1 hq1).eventually logSU_eq_lg_near] with x h1 h2
    exact h2 _ h1
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hM : ContDiffAt ℝ k (Mq K i A L) 0 :=
    (contDiffAt_Mq K i A hL hLc).of_le (by exact_mod_cast Nat.le_succ k)
  have hl : ContDiffAt ℝ k (YMFlow.Lib.SUChart.lg N) (Mq K i A L 0) := by
    rw [Mq_zero K i A hL hq1]; exact YMFlow.Lib.SUChart.contDiffAt_lg.of_le (by exact_mod_cast le_top)
  exact hl.comp 0 hM

theorem rho_mul_inv' (V W : SU N) : YMFlow.rho (W * V⁻¹) = YMFlow.rho (V * W⁻¹) := by
  rw [← YMFlow.Lib.Misc.rho_inv (V * W⁻¹), mul_inv_rev, inv_inv]

theorem Rρ_eq_near (K : Construction N ε) (i : Dir) (A : Lie N) (hq1 : K.q i 1 = 1) :
    Rρ K i A =ᶠ[𝓝 0] phiE ∘ Lq K i A := by
  obtain ⟨L, hLc, hL⟩ := exists_lgk (N := N) 1
  have ht : Tendsto (fun x : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) =>
      ((K.q i (Gq K x.2) * (expSU (x.1 • A))⁻¹ : SU N) : YMFlow.Lib.SUChart.Mat N)) (𝓝 0) (𝓝 1) :=
    (tendsto_Mq K i A hL hLc hq1).congr' ((q_near K i A hL).mono fun x h => h.symm)
  filter_upwards [ht.eventually eventually_expSU_logSU] with x hx
  have h := hx (K.q i (Gq K x.2) * (expSU (x.1 • A))⁻¹).2
  rw [Subtype.coe_eta] at h
  rw [Rρ_eq_rho, Function.comp_apply, phiE, Lq, h]
  exact (rho_mul_inv' _ _).symm

theorem q_translate (K : Construction N ε) (i : Dir) (z : Pt ℤ) (b a : Field ℤ (Lie N)) :
    K.q i (translate z (expMul b (expMul a 1))) = K.q i (Gq K (rB (YMFlow.Lib.Taylor.XB K) z b, rB (YMFlow.Lib.Taylor.XB K) z a)) := by
  apply dep_q K i
  intro l hl
  have hl' : l ∈ YMFlow.Lib.Taylor.XB K := hl
  simp only [Gq, translate, expMul, extendZero, dif_pos hl', rB]
  rfl

/-- **`Q'` is the derivative of `Lq`.** -/
theorem qDerivAt_eq (K : Construction N ε) (X : Lie N) (t : ℝ) (f e : Link ℤ) (Y : Lie N)
    (hD : DifferentiableAt ℝ (Lq K f.2 (magA1 X f))
      (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), t • rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X)))) :
    qDerivAt K (magTilde K.b X t) (magField X t) f e Y =
      fderiv ℝ (Lq K f.2 (magA1 X f)) (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), t • rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X)))
        (0, (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y, 0)) := by
  set w := rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X)
  set β := rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y
  have hfun : (fun s : ℝ => logSU (K.q f.2 (translate (coarseZ K.b f.1)
      (expMul (s • atLink e Y) (magTilde K.b X t))) * (magField X t f)⁻¹)) =
      Lq K f.2 (magA1 X f) ∘ fun s : ℝ => ((t, (s • β, t • w)) : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) := by
    funext s
    rw [magTilde_eq, q_translate, magField_eq_expMul, rB_smul, rB_smul]
    rfl
  unfold qDerivAt
  rw [hfun]
  have hc : HasDerivAt (fun s : ℝ => ((t, (s • β, t • w)) : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))))
      ((0 : ℝ), (β, (0 : YMFlow.Lib.Taylor.XB K → Lie N))) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((?_ : HasDerivAt (fun s : ℝ => s • β) β 0).prodMk (hasDerivAt_const _ _))
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const β
  have hD' : HasFDerivAt (Lq K f.2 (magA1 X f)) (fderiv ℝ (Lq K f.2 (magA1 X f)) (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), t • w)))
      ((t, ((0 : ℝ) • β, t • w)) : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) := by
    rw [zero_smul]; exact hD.hasFDerivAt
  exact (hD'.comp_hasDerivAt (0 : ℝ) hc).deriv

/-- The second derivative of a coarse term where `Lq` vanishes. -/
theorem Ψρ2_eq_inner (K : Construction N ε) (i : Dir) (A : Lie N) (β β' v : YMFlow.Lib.Taylor.XB K → Lie N) (t : ℝ)
    (ha : Rρ K i A =ᶠ[𝓝 (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), v))] phiE ∘ Lq K i A)
    (hb : ContDiffAt ℝ 2 (Lq K i A) (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), v)))
    (hc : Lq K i A (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), v)) = 0) :
    Ψρ2 K i A β β' (t, v) =
      inner ℝ (fderiv ℝ (Lq K i A) (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), v)) (0, (β, 0)))
        (fderiv ℝ (Lq K i A) (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), v)) (0, (β', 0))) := by
  unfold Ψρ2
  rw [(ha.iteratedFDeriv ℝ 2).eq_of_nhds]
  have h := iteratedFDeriv_two_comp (g := phiE) (contDiff_phiE.contDiffAt) hb
    ((0 : ℝ), (β, (0 : YMFlow.Lib.Taylor.XB K → Lie N))) ((0 : ℝ), (β', (0 : YMFlow.Lib.Taylor.XB K → Lie N)))
  refine h.trans ?_
  rw [hc, iteratedFDeriv_phiE_two, fderiv_phiE_zero]
  simp

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ}

/-- The curve `t ↦ (t, 0, t rB Ã)`. -/
def curveρ (K : Construction N ε) (X : Lie N) (f : Link ℤ) (t : ℝ) : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) :=
  (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), t • rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X)))

theorem contDiff_curveρ (K : Construction N ε) (X : Lie N) (f : Link ℤ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (curveρ K X f) :=
  contDiff_id.prodMk (contDiff_const.prodMk (contDiff_id.smul contDiff_const))

theorem curveρ_zero (K : Construction N ε) (X : Lie N) (f : Link ℤ) : curveρ K X f 0 = 0 := by
  simp only [curveρ, zero_smul]; rfl

theorem tendsto_curveρ (K : Construction N ε) (X : Lie N) (f : Link ℤ) :
    Tendsto (curveρ K X f) (𝓝 0) (𝓝 0) := by
  have := ((contDiff_curveρ K X f (k := 0)).continuous).tendsto 0
  rwa [curveρ_zero] at this

theorem expMul_zero_tilde (K : Construction N ε) (X : Lie N) (t : ℝ) :
    expMul (0 : Field ℤ (Lie N)) (expMul (t • aT K.b X) 1) = magTilde K.b X t := by
  rw [magTilde_eq]; funext l; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `Q'_f(Y at e) = 0` unless `f ∈ Fbox e`. -/
theorem qD_eq_zero (K : Construction N ε) (U V : Field ℤ (SU N)) (f e : Link ℤ) (Y : Lie N)
    (hf : f ∉ Fbox e (K.R₀ * K.b)) : qDerivAt K U V f e Y = 0 := by
  unfold qDerivAt
  have hq : ∀ s : ℝ, K.q f.2 (translate (coarseZ K.b f.1) (expMul (s • atLink e Y) U)) =
      K.q f.2 (translate (coarseZ K.b f.1) U) := fun s => by
    apply dep_q K f.2
    intro l hl
    have hl' : l ∈ YMFlow.Lib.Taylor.XB K := hl
    have hrv := congrFun (rv_SB_eq_zero K e f Y hf) ⟨l, hl'⟩
    have hrv' : atLink e Y (l.1 + coarseZ K.b f.1, l.2) = 0 := hrv
    simp only [translate, expMul, Pi.smul_apply, hrv', smul_zero, YMFlow.Lib.SUChart.expSU_zero', one_mul]
  have h : (fun s : ℝ => logSU (K.q f.2 (translate (coarseZ K.b f.1) (expMul (s • atLink e Y) U)) * (V f)⁻¹)) =
      fun _ => logSU (K.q f.2 (translate (coarseZ K.b f.1) U) * (V f)⁻¹) := by
    funext s
    rw [hq s]
  rw [h, deriv_const]

/-- `[tⁱ]⟨u_α, Q'_f(Y at e)⟩` along `(U^{(t)}, Ũ^{(t)})`. -/
def Tq (K : Construction N ε) (X : Lie N) (i : ℕ) (f : Link ℤ) (α : LieIdx N) (e : Link ℤ) (Y : Lie N) : ℝ :=
  taylorCoeff i fun t => inner ℝ (lieBasis N α) (qDerivAt K (magTilde K.b X t) (magField X t) f e Y)

theorem Tq_eq_zero (K : Construction N ε) (X : Lie N) (i : ℕ) (f : Link ℤ) (α : LieIdx N) (e : Link ℤ)
    (Y : Lie N) (hf : f ∉ Fbox e (K.R₀ * K.b)) : Tq K X i f α e Y = 0 := by
  unfold Tq
  simp only [qD_eq_zero K _ _ f e Y hf, inner_zero_right]
  exact taylorCoeff_zero_fun i

/-- The sum `Σ_f Σ_α [tⁱ]⟨u_α, Q'_f(Y at e)⟩ [tʲ]⟨u_α, Q'_f(Y' at e')⟩`. -/
def Sq (K : Construction N ε) (X : Lie N) (i j : ℕ) (e e' : Link ℤ) (Y Y' : Lie N) : ℝ :=
  ∑ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b), ∑ α, Tq K X i f α e Y * Tq K X j f α e' Y'

theorem link_one (z : Pt ℤ) (d : CellIdx 1 N) : d.link z = (z, d.2.1) := by
  refine Prod.ext ?_ rfl
  funext k
  simp [CellIdx.link]

theorem qPrime_apply (K : Construction N ε) (X : Lie N) (i : Fin 3) (z y : Pt ℤ) (d : CellIdx 1 N)
    (x : CellIdx K.b N) : qPrime K X i z y d x = Tq K X i (z, d.2.1) d.2.2 (x.link y) (lieBasis N x.2.2) := by
  simp only [qPrime, tKernelGen, Tq, link_one]

/-- **The entries of `Q'*Q'`.** -/
theorem qq_apply (K : Construction N ε) (X : Lie N) (n : Fin 3) (y y' : Pt ℤ) (x x' : CellIdx K.b N) :
    ((qPrime K X).adj.mul (qPrime K X)) n y y' x x' =
      ∑ i : Fin 3, ∑ j : Fin 3, if (i : ℕ) + j = n then
        Sq K X i j (x.link y) (x'.link y') (lieBasis N x.2.2) (lieBasis N x'.2.2) else 0 := by
  unfold TKernel.mul
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  swap
  · rfl
  set e := x.link y
  set e' := x'.link y'
  set F2 := Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b)
  set Z := (Finset.univ.biUnion fun u : CellIdx K.b N => Fbox (u.link y) (K.R₀ * K.b)).image Prod.fst
  have hterm : ∀ z d, ((qPrime K X).adj i y z) x d * qPrime K X j z y' d x' =
      Tq K X i (z, d.2.1) d.2.2 e (lieBasis N x.2.2) * Tq K X j (z, d.2.1) d.2.2 e' (lieBasis N x'.2.2) := by
    intro z d
    simp only [TKernel.adj, Matrix.transpose_apply, qPrime_apply]
    rfl
  have hz : ∀ z ∉ Z, (qPrime K X).adj i y z * qPrime K X j z y' = 0 := by
    intro z hz
    ext u v
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have hd : ((z, d.2.1) : Link ℤ) ∉ Fbox (u.link y) (K.R₀ * K.b) := fun h =>
      hz (Finset.mem_image.2 ⟨(z, d.2.1), Finset.mem_biUnion.2 ⟨u, Finset.mem_univ _, h⟩, rfl⟩)
    simp only [TKernel.adj, Matrix.transpose_apply, qPrime_apply]
    rw [Tq_eq_zero K X i _ _ _ _ hd, zero_mul]
  unfold KernelM.comp
  rw [tsum_eq_sum (s := Z) hz, Matrix.sum_apply]
  simp only [Matrix.mul_apply, hterm]
  -- the sum over the cell coordinates `d = (0, i, α)` of the coarse lattice
  have hd : ∀ z : Pt ℤ, ∑ d : CellIdx 1 N, Tq K X i (z, d.2.1) d.2.2 e (lieBasis N x.2.2) *
      Tq K X j (z, d.2.1) d.2.2 e' (lieBasis N x'.2.2) =
      ∑ k : Dir, ∑ α, Tq K X i (z, k) α e (lieBasis N x.2.2) * Tq K X j (z, k) α e' (lieBasis N x'.2.2) := by
    intro z
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
  simp only [hd]
  unfold Sq
  rw [← Finset.sum_product' (f := fun z k => ∑ α, Tq K X i (z, k) α e (lieBasis N x.2.2) *
    Tq K X j (z, k) α e' (lieBasis N x'.2.2))]
  set H : Link ℤ → ℝ := fun f => ∑ α, Tq K X i f α e (lieBasis N x.2.2) * Tq K X j f α e' (lieBasis N x'.2.2)
  have hH : ∀ f, f ∉ Fbox e (K.R₀ * K.b) → H f = 0 := fun f hf =>
    Finset.sum_eq_zero fun α _ => by rw [Tq_eq_zero K X i _ _ _ _ hf, zero_mul]
  have s1 : ∑ f ∈ F2, H f = ∑ f ∈ F2 ∪ Z ×ˢ (Finset.univ : Finset Dir), H f :=
    Finset.sum_subset Finset.subset_union_left fun f _ hf =>
      hH f fun h => hf (Finset.mem_union_left _ h)
  have s2 : ∑ f ∈ Z ×ˢ (Finset.univ : Finset Dir), H f = ∑ f ∈ F2 ∪ Z ×ˢ (Finset.univ : Finset Dir), H f :=
    Finset.sum_subset Finset.subset_union_right fun f _ hf => hH f fun h => hf
      (Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨f, Finset.mem_biUnion.2 ⟨x, Finset.mem_univ _, h⟩, rfl⟩,
        Finset.mem_univ _⟩)
  exact s2.trans s1.symm

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Filter Topology
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `Q_f(Ũ^{(t)}) = U^{(t)}_f`, from l.image (i) and the gauge covariance of `q`. -/
theorem q_tilde (K : Construction N ε) (X : Lie N) (t : ℝ)
    (hs : absSU (expSU ((t / (K.b : ℝ) ^ 2) • X)) ≤ K.δ₀)
    (him : ∀ (y : Pt ℤ) (i : Dir),
      K.q i (translate (coarseZ K.b y) (magField X (t / (K.b : ℝ) ^ 2))) = magField X t (y, i))
    (f : Link ℤ) :
    K.q f.2 (translate (coarseZ K.b f.1) (magTilde K.b X t)) = magField X t f := by
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  set M := magField X (t / (K.b : ℝ) ^ 2)
  set G := cellTreeGaugeZ K.b M
  have hG : ∀ u, G (coarseZ K.b u) = 1 := by
    intro u
    simp only [G, M, cellTreeGaugeZ_magField, phB, coarseZ, Int.mul_emod_right, Int.cast_zero, mul_zero]
    rw [zero_smul, YMFlow.Lib.SUChart.expSU_zero']
  have hM := hol_translate_magField hN X _ K.δ₀ K.δ₀_pos.le hs (coarseZ K.b f.1)
  rw [show magTilde K.b X t = gaugeAct G M from rfl, YMFlow.Lib.Misc.translate_gaugeAct,
    YMFlow.Lib.Torus.q_gauge K _ _ f.2 hM (fun p => by rw [YMFlow.Lib.Haar.absSU_hol_gauge]; exact hM p), him, zero_add, hG]
  have : coarseZ K.b (unit f.2) + coarseZ K.b f.1 = coarseZ K.b (unit f.2 + f.1) := by
    funext k; simp only [coarseZ, Pi.add_apply]; ring
  rw [this, hG, one_mul, inv_one, mul_one]

/-- The sum of the terms `ρ(V_f Q_f(·)⁻¹)` is stationary at `Ũ^{(t)}`. -/
theorem rho_part (K : Construction N ε) (X : Lie N) (t : ℝ)
    (hs : absSU (expSU ((t / (K.b : ℝ) ^ 2) • X)) ≤ K.δ₀)
    (him : ∀ (y : Pt ℤ) (i : Dir),
      K.q i (translate (coarseZ K.b y) (magField X (t / (K.b : ℝ) ^ 2))) = magField X t (y, i))
    (e : Link ℤ) (Y : Lie N) :
    HasDerivAt (fun s : ℝ => ∑' f, rhoT K (magField X t) (magTilde K.b X t) e Y f s) 0 0 := by
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  set V := magField X t
  set U := magTilde K.b X t
  have hU := hol_translate_magTilde hN K.b X t K.δ₀ K.δ₀_pos.le hs
  have hq : ∀ f : Link ℤ, K.q f.2 (translate (coarseZ K.b f.1) U) = V f := q_tilde K X t hs him
  have hT0 : ∀ f s, rhoT K V U e Y f s = YMFlow.rho (V f * (K.q f.2 (expMul (s • translate (coarseZ K.b f.1)
      (atLink e Y)) (translate (coarseZ K.b f.1) U)))⁻¹) := by
    intro f s
    rw [rhoT, hq, mul_inv_cancel, YMFlow.Lib.Misc.rho_one hN, sub_zero]
    rfl
  have hd : ∀ f, HasDerivAt (rhoT K V U e Y f) 0 0 := by
    intro f
    obtain ⟨d, hd⟩ := rho_term_hasDerivAt K (translate (coarseZ K.b f.1) U) (hU _) f.2
      (translate (coarseZ K.b f.1) (atLink e Y)) (V f)
    have hd' : HasDerivAt (rhoT K V U e Y f) d 0 :=
      hd.congr_of_eventuallyEq (Eventually.of_forall fun s => hT0 f s)
    have h0 : rhoT K V U e Y f 0 = 0 := by rw [rhoT, YMFlow.Lib.Misc.expMul_zero_smul, sub_self]
    have hmin : IsLocalMin (rhoT K V U e Y f) 0 := Eventually.of_forall fun s => by
      rw [h0, hT0]; exact (YMFlow.Lib.Misc.rho_mem_Icc' _).1
    rw [hmin.hasDerivAt_eq_zero hd'] at hd'
    exact hd'
  have hsum : (fun s : ℝ => ∑' f, rhoT K V U e Y f s) =
      fun s => ∑ f ∈ Fbox e (K.R₀ * K.b), rhoT K V U e Y f s :=
    funext fun s => tsum_eq_sum fun f hf => rhoT_eq_zero K V U e Y f hf s
  rw [hsum]
  have h2 : HasDerivAt (∑ f ∈ Fbox e (K.R₀ * K.b), rhoT K V U e Y f)
      (∑ f ∈ Fbox e (K.R₀ * K.b), (0 : ℝ)) 0 := HasDerivAt.sum fun f _ => hd f
  rw [Finset.sum_const_zero] at h2
  convert h2 using 1
  funext s
  rw [Finset.sum_apply]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **The coarse terms vanish along `Ũ^{(t)}`**: `ρ(U^{(t)}_f Q_f(exp(sY_e)Ũ^{(t)})⁻¹)` is minimal at `s = 0`. -/
theorem rho_exact (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1)
    (e : Link ℤ) (Y : Lie N) (f : Link ℤ) :
    (fun t => Ψρ K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)
      (t, t • rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X))) =ᶠ[𝓝 0] fun _ => 0 := by
  obtain ⟨t₀, ht₀, hI⟩ := hI
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  obtain ⟨η, hη, hηA⟩ := YMFlow.Lib.SUChart.exists_absSU_expSU_lt hN K.δ₀_pos
  set w := rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X)
  set β := rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y
  set A := magA1 X f
  -- differentiability near `0`
  have hR := (contDiffAt_Rρ K f.2 A 1).eventually (by simp)
  have hcurve : Tendsto (fun t : ℝ => ((t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), t • w)) : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))))
      (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ => ((t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), t • w)) : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) := by
      fun_prop
    have h0 : ((0 : ℝ), ((0 : YMFlow.Lib.Taylor.XB K → Lie N), (0 : ℝ) • w)) = (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) := by
      rw [zero_smul]; rfl
    have := hc.tendsto 0
    rwa [h0] at this
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| < min t₀ η := by
    have : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
    exact this.eventually (gt_mem_nhds (lt_min ht₀ hη))
  filter_upwards [hcurve.eventually hR, hsmall] with t hRt ht
  have hD : DifferentiableAt ℝ (Rρ K f.2 A) (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), t • w)) := hRt.differentiableAt one_ne_zero
  -- the curve `s ↦ (t, s β, t w)`
  have hc : HasDerivAt (fun s : ℝ => ((t, (s • β, t • w)) : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))))
      ((0 : ℝ), (β, (0 : YMFlow.Lib.Taylor.XB K → Lie N))) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((?_ : HasDerivAt (fun s : ℝ => s • β) β 0).prodMk (hasDerivAt_const _ _))
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const β
  have hD' : HasFDerivAt (Rρ K f.2 A) (fderiv ℝ (Rρ K f.2 A) (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), t • w)))
      ((t, ((0 : ℝ) • β, t • w)) : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) := by
    rw [zero_smul]; exact hD.hasFDerivAt
  have hg := hD'.comp_hasDerivAt (0 : ℝ) hc
  -- the minimum
  have hb2 : (1 : ℝ) ≤ (K.b : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ K.b := by exact_mod_cast K.three_le_b
    nlinarith
  have hsle : |t / (K.b : ℝ) ^ 2| ≤ |t| := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (K.b : ℝ) ^ 2)]
    exact div_le_self (abs_nonneg t) hb2
  have hs : absSU (expSU ((t / (K.b : ℝ) ^ 2) • X)) ≤ K.δ₀ := by
    refine (hηA _ ?_).le
    rw [norm_smul, hX, mul_one, Real.norm_eq_abs]
    exact hsle.trans_lt (ht.trans_le (min_le_right _ _))
  have him := (hI X hX t (ht.le.trans (min_le_left _ _))).1
  have hq := q_tilde K X t hs him f
  have hnn : ∀ s : ℝ, 0 ≤ Rρ K f.2 A (t, (s • β, t • w)) := fun s => by
    unfold Rρ Gc gρ; exact (YMFlow.Lib.Misc.rho_mem_Icc' _).1
  have h0 : Rρ K f.2 A (t, ((0 : ℝ) • β, t • w)) = 0 := by
    have ht := translate_expMul (gρ K (expSU (t • A)) f.2) (YMFlow.Lib.Taylor.XB K) (dep_gρ K _ f.2) (coarseZ K.b f.1) 0
      (t • aT K.b X) 1
    have e1 : (0 : YMFlow.Lib.Taylor.XB K → Lie N) = rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) 0 := rfl
    have e2 : t • w = rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (t • aT K.b X) := (rB_smul _ _ _ _).symm
    have e3 : expMul (0 : Field ℤ (Lie N)) (expMul (t • aT K.b X) 1) = magTilde K.b X t := by
      rw [magTilde_eq]; funext l; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
    show Gc (gρ K (expSU (t • A)) f.2) (YMFlow.Lib.Taylor.XB K) 1 ((0 : ℝ) • β, t • w) = 0
    rw [zero_smul, e1, e2]
    change Gc (gρ K (expSU (t • A)) f.2) (YMFlow.Lib.Taylor.XB K) (translate (coarseZ K.b f.1) 1)
      (rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) 0, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (t • aT K.b X)) = 0
    rw [← ht, e3]
    unfold gρ
    rw [hq, magField_eq_expMul, mul_inv_cancel, YMFlow.Lib.Misc.rho_one hN]
  have hmin : IsLocalMin (Rρ K f.2 A ∘ fun s : ℝ => ((t, (s • β, t • w)) : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))))
      0 := Eventually.of_forall fun s => by
    simp only [Function.comp_apply]
    rw [h0]; exact hnn s
  have := hmin.hasDerivAt_eq_zero hg
  exact this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology Matrix.Norms.Frobenius
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ}

/-- `Q(Ũ^{(t)}) = U^{(t)}` for small `t` (l.image (i)). -/
theorem q_tilde_near (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, |t| < t₁ → ∀ f : Link ℤ,
      K.q f.2 (translate (coarseZ K.b f.1) (magTilde K.b X t)) = magField X t f := by
  obtain ⟨t₀, ht₀, hI⟩ := hI
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  obtain ⟨η, hη, hηA⟩ := YMFlow.Lib.SUChart.exists_absSU_expSU_lt hN K.δ₀_pos
  refine ⟨min t₀ η, lt_min ht₀ hη, fun t ht f => ?_⟩
  have hb2 : (1 : ℝ) ≤ (K.b : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ K.b := by exact_mod_cast K.three_le_b
    nlinarith
  have hsle : |t / (K.b : ℝ) ^ 2| ≤ |t| := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (K.b : ℝ) ^ 2)]
    exact div_le_self (abs_nonneg t) hb2
  have hs : absSU (expSU ((t / (K.b : ℝ) ^ 2) • X)) ≤ K.δ₀ := by
    refine (hηA _ ?_).le
    rw [norm_smul, hX, mul_one, Real.norm_eq_abs]
    exact hsle.trans_lt (ht.trans_le (min_le_right _ _))
  exact q_tilde K X t hs (hI X hX t (ht.le.trans (min_le_left _ _))).1 f

theorem q_one (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1) (i : Dir) :
    K.q i 1 = 1 := by
  obtain ⟨t₁, ht₁, h⟩ := q_tilde_near K hI X hX
  have h0 := h 0 (by rw [abs_zero]; exact ht₁) ((0 : Pt ℤ), i)
  rw [magTilde_zero, magField_eq_expMul, smul_eq_zero.2 (Or.inl rfl), YMFlow.Lib.SUChart.expSU_zero'] at h0
  exact h0

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ}

/-- **The coarse term of the Hessian along the curve.** -/
theorem rho_term_eq (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1)
    (f e e' : Link ℤ) (Y Y' : Lie N) :
    ∀ᶠ t in 𝓝 (0 : ℝ), hterm (gρ K (magField X t f) f.2) (coarseZ K.b f.1) (magTilde K.b X t) e e' Y Y' =
      inner ℝ (qDerivAt K (magTilde K.b X t) (magField X t) f e Y)
        (qDerivAt K (magTilde K.b X t) (magField X t) f e' Y') := by
  set A := magA1 X f
  set w := rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (aT K.b X)
  have hq1 := q_one K hI X hX f.2
  obtain ⟨t₁, ht₁, hq⟩ := q_tilde_near K hI X hX
  have hR2 := (contDiffAt_Rρ K f.2 A 2).eventually (by simp)
  have hL2 := (contDiffAt_Lq K f.2 A hq1 2).eventually (by simp)
  have hE := (Rρ_eq_near K f.2 A hq1).eventually_nhds
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| < t₁ := by
    have : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
    exact this.eventually (gt_mem_nhds ht₁)
  have hc := tendsto_curveρ K X f
  filter_upwards [hc.eventually hR2, hc.eventually hL2, hc.eventually hE, hsmall] with t h1 h2 h3 h4
  have hD : ContDiffAt ℝ 2 (Rρ K f.2 A) (t, (0, rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (t • aT K.b X))) := by
    rw [rB_smul]; exact h1
  have hl : hterm (gρ K (magField X t f) f.2) (coarseZ K.b f.1) (magTilde K.b X t) e e' Y Y' =
      Ψρ2 K f.2 A (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y') (t, t • w) := by
    rw [magTilde_eq, show magField X t f = expSU (t • A) from magField_eq_expMul X t f,
      hterm_rho_eq K f.2 A t (coarseZ K.b f.1) (t • aT K.b X) e e' Y Y' hD, rB_smul]
  have h0 : Lq K f.2 A (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), t • w)) = 0 := by
    unfold Lq
    have e1 := q_translate K f.2 (coarseZ K.b f.1) 0 (t • aT K.b X)
    rw [rB_smul, rB_zero, expMul_zero_tilde, hq t h4 f, magField_eq_expMul] at e1
    rw [← e1, mul_inv_cancel, YMFlow.Lib.SUChart.logSU_one]
  have hd : DifferentiableAt ℝ (Lq K f.2 A) (t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), t • w)) :=
    h2.differentiableAt (by norm_num)
  rw [hl, Ψρ2_eq_inner K f.2 A _ _ (t • w) t h3 h2 h0, qDerivAt_eq K X t f e Y hd, qDerivAt_eq K X t f e' Y' hd]

/-- **The entries of `Q'` are smooth in `t`.** -/
theorem contDiffAt_qD (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1)
    (f e : Link ℤ) (Y u : Lie N) (k : ℕ) :
    ContDiffAt ℝ k (fun t => inner ℝ u (qDerivAt K (magTilde K.b X t) (magField X t) f e Y)) 0 := by
  set A := magA1 X f
  have hq1 := q_one K hI X hX f.2
  have hF : ContDiffAt ℝ k (fderiv ℝ (Lq K f.2 A)) (curveρ K X f 0) := by
    rw [curveρ_zero]
    exact (contDiffAt_Lq K f.2 A hq1 (k + 1)).fderiv_right (by push_cast; exact le_rfl)
  have h1 : ContDiffAt ℝ k (fun t => fderiv ℝ (Lq K f.2 A) (curveρ K X f t)) 0 :=
    hF.comp 0 (contDiff_curveρ K X f).contDiffAt
  have h2 : ContDiffAt ℝ k (fun t => inner ℝ u (fderiv ℝ (Lq K f.2 A) (curveρ K X f t)
      (0, (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y, 0)))) 0 :=
    (innerSL ℝ u).contDiff.contDiffAt.comp 0
      ((ContinuousLinearMap.apply ℝ (Lie N) ((0 : ℝ), (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y, (0 : YMFlow.Lib.Taylor.XB K → Lie N)))).contDiff.contDiffAt.comp 0 h1)
  refine h2.congr_of_eventuallyEq ?_
  have hL1 := (contDiffAt_Lq K f.2 A hq1 1).eventually (by simp)
  filter_upwards [(tendsto_curveρ K X f).eventually hL1] with t ht
  rw [qDerivAt_eq K X t f e Y (ht.differentiableAt (by norm_num))]
  rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem wterm_chart (W : LocalTerms N c Cj) (x : Pt ℤ) (Y : Finset (Link ℤ)) :
    ContDiffAt ℝ 2 (chart (fun U => W.a Y (translate x U)) (shiftLinks x Y) 1) 0 :=
  ((YMFlow.Lib.OneStep.isCk_translate x (W.dep Y) (W.smooth Y)) 1).of_le (WithTop.coe_le_coe.2 (by exact le_top))

/-- `dirDeriv` of a term `β a_Y ∘ θ_x ∘ exp`. -/
theorem dirDeriv_wterm (W : LocalTerms N c Cj) (β : ℝ) (x : Pt ℤ) (Y : Finset (Link ℤ))
    (e e' : Link ℤ) (X X' : Lie N) :
    dirDeriv (fun A => β * W.a Y (translate x (expField A))) 0 ![e, e'] ![X, X'] =
      β * derivForm (fun U => W.a Y (translate x U)) (shiftLinks x Y) 2 ![e, e'] ![X, X'] := by
  have hd := YMFlow.Lib.OneStep.dependsOn_translate x (W.dep Y)
  have hk := wterm_chart W x Y
  rw [dirDeriv_eq (g := fun U => β * W.a Y (translate x U)) (dependsOn_const_mul hd β)
    (by exact hk.const_smul β) e e' X X']
  have e1 : chart (fun U => β * W.a Y (translate x U)) (shiftLinks x Y) 1 =
      fun a => β • chart (fun U => W.a Y (translate x U)) (shiftLinks x Y) 1 a := by
    funext a; rfl
  rw [e1, iteratedFDeriv_const_smul_apply' hk]
  simp only [smul_apply, smul_eq_mul]
  rw [hess_chart_eq_derivForm]

theorem smoothSlicesAt_wterm (W : LocalTerms N c Cj) (β : ℝ) (x : Pt ℤ) (Y : Finset (Link ℤ)) :
    SmoothSlicesAt 2 (fun A => β * W.a Y (translate x (expField A))) 0 :=
  smoothSlicesAt_of (g := fun U => β * W.a Y (translate x U))
    (dependsOn_const_mul (YMFlow.Lib.OneStep.dependsOn_translate x (W.dep Y)) β) (by exact (wterm_chart W x Y).const_smul β)

theorem coverForm_perm (W : LocalTerms N c Cj) (l : ℕ) (hl : 1 ≤ l) (σ : Equiv.Perm (Fin l))
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    coverForm W.a l hl (es ∘ σ) (Xs ∘ σ) = coverForm W.a l hl es Xs := by
  rw [YMFlow.Lib.Series.coverForm_apply', YMFlow.Lib.Series.coverForm_apply']
  exact tsum_congr fun t => derivForm_perm _ _ (YMFlow.Lib.Torus.isCk_shift (W.smooth t.2) t.1) l σ es Xs

theorem actionForms_perm {q : ℕ} (W' : Fin (q + 1) → LocalAction N c Cj) (h l : ℕ)
    (σ : Equiv.Perm (Fin l)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    actionForms W' h l (es ∘ σ) (Xs ∘ σ) = actionForms W' h l es Xs := by
  unfold actionForms
  split_ifs with h1 h2
  · exact coverForm_perm (W' ⟨h, h2⟩).toLocalTerms l h1 σ es Xs
  · rfl
  · rfl

theorem jetComb_perm {q : ℕ} (a : ℕ → ℝ) (W' : Fin (q + 1) → LocalAction N c Cj) (j l : ℕ)
    (σ : Equiv.Perm (Fin l)) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    M2.jetComb q a (actionForms W') j l (es ∘ σ) (Xs ∘ σ) =
      M2.jetComb q a (actionForms W') j l es Xs := by
  unfold M2.jetComb
  split_ifs
  · simp only [Finset.sum_apply, Pi.smul_apply, sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [actionForms_perm]
  · rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ}
variable (K : Construction N ε)

/-- The derivative of `t ↦ q̂_i(t c)` at `0` is `T̄` of the extension by zero. -/
theorem hasDerivAt_qhat_line (i : Dir) (c : Cc K) :
    HasDerivAt (fun t : ℝ => qhat K i (t • c))
      (fun s u => (Tbar K.b K.r K.R₀ K.ψ (extendZero (XB K) c) ((0 : Pt ℤ), i)).mat s u) 0 := by
  have hfun : (fun t : ℝ => qhat K i (t • c)) = fun t : ℝ => fun s u =>
      ((K.q i (expField (t • extendZero (XB K) c)) : SU N) : Matrix (Fin N) (Fin N) ℂ) s u := by
    funext t
    have : expMul (extendZero (XB K) (t • c)) (1 : Field ℤ (SU N)) =
        expField (t • extendZero (XB K) c) := by
      funext e; simp [expMul, expField, YMFlow.Lib.Torus.extendZero_smul_Taylor]
    unfold qhat chartSU
    rw [this]
  rw [hfun]
  exact K.q_deriv i (extendZero (XB K) c)

theorem comp_eq (z : ℂ) (b : Bool) : YMFlow.Lib.Torus.comp z b = compL b z := by
  cases b <;> simp [YMFlow.Lib.Torus.comp, compL]

theorem ucomp_zero (i : Dir) (j : YMFlow.Lib.Misc.Idx N) : YMFlow.Lib.Torus.ucomp K i j 0 = 0 := by
  have e : YMFlow.Lib.Torus.phiE K i 0 j.1 j.2.1 = 0 := by
    simp only [YMFlow.Lib.Torus.phiE, Prod.fst_zero, Prod.snd_zero, qhat_zero, YMFlow.Lib.Taylor.expE, YMFlow.Lib.SUChart.expSU_zero']
    simp
  simp [YMFlow.Lib.Torus.ucomp, e, YMFlow.Lib.Torus.comp]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ} (K : Construction N ε)

theorem ucomp_contDiffAt_n (i : Dir) (j : YMFlow.Lib.Misc.Idx N) (n : ℕ) : ContDiffAt ℝ n (YMFlow.Lib.Torus.ucomp K i j) 0 := by
  have h1 : ContDiffAt ℝ n (fun w : Cc K × Lie N => YMFlow.Lib.Torus.phiE K i w j.1 j.2.1) 0 := by
    have ha : ContDiffAt ℝ n (fun w : Cc K × Lie N => (YMFlow.Lib.Taylor.expE _) w.2 j.1 j.2.1) 0 :=
      ((contDiff_apply_apply ℝ ℂ j.1 j.2.1).comp (YMFlow.Lib.Torus.contDiff_expE.comp contDiff_snd)).contDiffAt
    have hq : ContDiffAt ℝ n (fun w : Cc K × Lie N => qhat K i w.1 j.1 j.2.1) 0 := by
      have := qhat_contDiffAt_n K i n
      have h2 : ContDiffAt ℝ n (fun w : Cc K × Lie N => qhat K i w.1) 0 :=
        ContDiffAt.comp (g := qhat K i) (f := Prod.fst) 0 (by simpa using this) contDiffAt_fst
      exact (contDiff_apply_apply ℝ ℂ j.1 j.2.1).contDiffAt.comp 0 h2
    exact ha.sub hq
  unfold YMFlow.Lib.Torus.ucomp YMFlow.Lib.Torus.comp
  split_ifs
  · exact Complex.reCLM.contDiff.contDiffAt.comp 0 h1
  · exact Complex.imCLM.contDiff.contDiffAt.comp 0 h1

theorem Hq_contDiffAt_n (i : Dir) (n : ℕ) : ContDiffAt ℝ n (YMFlow.Lib.Torus.Hq K i) 0 := by
  unfold YMFlow.Lib.Torus.Hq
  exact contDiffAt_const.mul (ContDiffAt.sum fun j _ => (ucomp_contDiffAt_n K i j n).pow 2)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ}
variable (K : Construction N ε)

theorem fderiv_ucomp_zero (i : Dir) (j : YMFlow.Lib.Misc.Idx N) (c : Cc K) :
    fderiv ℝ (YMFlow.Lib.Torus.ucomp K i j) 0 (c, 0) =
      -YMFlow.Lib.Torus.comp ((Tbar K.b K.r K.R₀ K.ψ (extendZero (XB K) c) ((0 : Pt ℤ), i)).mat j.1 j.2.1) j.2.2 := by
  set T := Tbar K.b K.r K.R₀ K.ψ (extendZero (XB K) c) ((0 : Pt ℤ), i)
  have hd : DifferentiableAt ℝ (YMFlow.Lib.Torus.ucomp K i j) 0 :=
    (YMFlow.Lib.Torus.ucomp_contDiffAt K i j).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => YMFlow.Lib.Torus.ucomp K i j (t • ((c, 0) : Cc K × Lie N)))
      (fderiv ℝ (YMFlow.Lib.Torus.ucomp K i j) 0 (c, 0)) 0 := by
    have hf : HasDerivAt (fun t : ℝ => t • ((c, 0) : Cc K × Lie N)) (c, 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((c, 0) : Cc K × Lie N)
    have hl : HasFDerivAt (YMFlow.Lib.Torus.ucomp K i j) (fderiv ℝ (YMFlow.Lib.Torus.ucomp K i j) 0)
        ((fun t : ℝ => t • ((c, 0) : Cc K × Lie N)) 0) := by
      simpa using hd.hasFDerivAt
    exact hl.comp_hasDerivAt (0 : ℝ) hf
  have hq : HasDerivAt (fun t : ℝ => qhat K i (t • c) j.1 j.2.1) (T.mat j.1 j.2.1) 0 :=
    hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_qhat_line K i c) j.1) j.2.1
  have h2 : HasDerivAt (fun t : ℝ => YMFlow.Lib.Torus.ucomp K i j (t • ((c, 0) : Cc K × Lie N)))
      (-YMFlow.Lib.Torus.comp (T.mat j.1 j.2.1) j.2.2) 0 := by
    have hfun : (fun t : ℝ => YMFlow.Lib.Torus.ucomp K i j (t • ((c, 0) : Cc K × Lie N))) =
        fun t => compL j.2.2 ((YMFlow.Lib.Taylor.expE _ (0 : Lie N) j.1 j.2.1) - qhat K i (t • c) j.1 j.2.1) := by
      funext t
      simp only [YMFlow.Lib.Torus.ucomp, YMFlow.Lib.Torus.phiE, comp_eq, Prod.smul_mk, smul_zero]
    rw [hfun, comp_eq, ← map_neg]
    have h3 := ((hasDerivAt_const (0 : ℝ) ((YMFlow.Lib.Taylor.expE _ (0 : Lie N) j.1 j.2.1))).sub hq)
    rw [zero_sub] at h3
    exact (compL j.2.2).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  exact h1.unique h2

/-- `D²H_i(0)[(c, 0), (c, 0)] = |(T̄ c)_{(0,i)}|²`. -/
theorem Hq_hess_zero (hN : 0 < N) (i : Dir) (c : Cc K) :
    iteratedFDeriv ℝ 2 (YMFlow.Lib.Torus.Hq K i) 0 ![(c, 0), (c, 0)] =
      ‖Tbar K.b K.r K.R₀ K.ψ (extendZero (XB K) c) ((0 : Pt ℤ), i)‖ ^ 2 := by
  set T := Tbar K.b K.r K.R₀ K.ψ (extendZero (XB K) c) ((0 : Pt ℤ), i)
  have hc : ∀ j : YMFlow.Lib.Misc.Idx N, ContDiffAt ℝ 2 (fun w => YMFlow.Lib.Torus.ucomp K i j w ^ 2) 0 := fun j =>
    ((YMFlow.Lib.Torus.ucomp_contDiffAt K i j).pow 2).of_le (by norm_num)
  have hHq : YMFlow.Lib.Torus.Hq K i = fun w => (2 * (N : ℝ))⁻¹ • ∑ j : YMFlow.Lib.Misc.Idx N, YMFlow.Lib.Torus.ucomp K i j w ^ 2 := by
    funext w; rfl
  rw [hHq, iteratedFDeriv_const_smul_apply' (ContDiffAt.sum fun j _ => hc j),
    iteratedFDeriv_fun_sum_apply (fun j _ => hc j)]
  have e := map_sum (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Cc K × Lie N) ℝ
    ![(c, 0), (c, 0)]) (fun j => iteratedFDeriv ℝ 2 (fun w => YMFlow.Lib.Torus.ucomp K i j w ^ 2) 0) Finset.univ
  simp only [ContinuousMultilinearMap.apply_apply] at e
  rw [smul_apply, e]
  have hj : ∀ j : YMFlow.Lib.Misc.Idx N, iteratedFDeriv ℝ 2 (fun w => YMFlow.Lib.Torus.ucomp K i j w ^ 2) 0 ![(c, 0), (c, 0)] =
      2 * YMFlow.Lib.Torus.comp (T.mat j.1 j.2.1) j.2.2 ^ 2 := by
    intro j
    rw [iter_sq_zero ((YMFlow.Lib.Torus.ucomp_contDiffAt K i j).of_le (by norm_num)) (ucomp_zero K i j),
      fderiv_ucomp_zero]
    ring
  simp only [hj, ← Finset.mul_sum]
  rw [YMFlow.Lib.Torus.sum_comp_sq (fun s t => T.mat s t), YMFlow.Lib.SUChart.lie_norm_sq, smul_eq_mul]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Nat
open Set Metric
variable {N : ℕ} {ε : ℝ}

theorem rho_eq_gt (K : Construction N ε) {Lf Lc : ℕ+} (f : Link (Torus Lc)) (Q : EF N Lf Lc) :
    YMFlow.rho (expField Q.2 f * (K.qLocal (expField Q.1) f)⁻¹) = YMFlow.Lib.Torus.gt K f.2 (ellR K f Q) := by
  unfold YMFlow.Lib.Torus.gt Construction.qLocal
  rw [YMFlow.Lib.Torus.q_eq_chart K f.2 _ (ellR K f Q).1 fun e he => rfl]
  rfl

/-- **The `ρ`-terms are good**, with constants uniform in the torus. -/
theorem good_rho (K : Construction N ε) (n : ℕ) : ∃ r : ℝ, 0 < r ∧ ∃ Λ : ℝ, 0 ≤ Λ ∧
    ∀ (Lf Lc : ℕ+), (Lf : ℕ) = K.b * Lc → ∀ e' : Link (Torus Lf),
      Good (fun Q : EF N Lf Lc => rhoSum K Q) r n (iotaE Lc e') Λ := by
  have hloc : ∀ i : Dir, ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ v : YMFlow.Lib.Taylor.Cc K × Lie N, ‖v‖ < r →
      ContDiffAt ℝ n (YMFlow.Lib.Torus.gt K i) v ∧ ∀ k ≤ n, ‖iteratedFDeriv ℝ k (YMFlow.Lib.Torus.gt K i) v‖ ≤ M :=
    fun i => local_bound n ((YMFlow.Lib.Torus.contDiffAt_gt K i).of_le (by exact_mod_cast YMFlow.Lib.Taylor.le_smooth n))
  choose rr hrr MM hMM hb using hloc
  set r : ℝ := Finset.univ.inf' Finset.univ_nonempty rr with hr
  have hr0 : 0 < r := (Finset.lt_inf'_iff _).2 fun i _ => hrr i
  set M : ℝ := ∑ i, MM i with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => hMM i
  refine ⟨r, hr0, M * (4 * (YMFlow.Lib.Taylor.XB K).card), by positivity, fun Lf Lc h e' => ?_⟩
  have hg : LocBound (fun f : Link (Torus Lc) => YMFlow.Lib.Torus.gt K f.2) r n (fun _ => M) := by
    intro f v hv
    have hv' : ‖v‖ < rr f.2 := lt_of_lt_of_le hv (Finset.inf'_le _ (Finset.mem_univ _))
    obtain ⟨h1, h2⟩ := hb f.2 v hv'
    exact ⟨h1, fun k hk => (h2 k hk).trans
      (Finset.single_le_sum (f := MM) (fun i _ => hMM i) (Finset.mem_univ _))⟩
  have hG := good_comp (π := fun f => ellR (Lf := Lf) K f) (fun f => norm_ellR_le K f) hg
    Summable.of_finite (iotaE Lc e') (fun f Z => norm_ellR_iota_le K e' f Z)
    Summable.of_finite
  have e : (fun Q : EF N Lf Lc => rhoSum K Q) = fun Q => ∑' f, YMFlow.Lib.Torus.gt K f.2 (ellR K f Q) := by
    funext Q
    rw [tsum_fintype, rhoSum]
    exact Finset.sum_congr rfl fun f _ => rho_eq_gt K f Q
  rw [e]
  refine hG.mono ?_
  rw [tsum_fintype, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_lamR_le K h e') hM0

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The summand `h` of `reproducedCoeff` as a finite sum over `(i, l)` with `2h + 2i + l = j + 2`. -/
theorem term_eq_JetForm {q : ℕ} (a : ℕ → ℝ) (W' : Fin (q + 1) → LocalAction N c Cj) (j : ℕ)
    (B : Link ℤ →₀ Lie N) (h : Fin (q + 1)) :
    (if 2 * (h : ℕ) ≤ j + 2 then
      taylorCoeff (j + 2 - 2 * h) (fun s : ℝ =>
        (1 + ∑ h' ∈ Finset.Icc 1 q, a h' * s ^ (2 * h')) ^ ((1 : ℤ) - (h : ℕ)) *
          (W' h).diff 1 (expField (s • (B : Link ℤ → Lie N))))
    else 0) =
      ∑ i ∈ Finset.range (j + 3), ∑ l ∈ Finset.range (j + 3),
        if 2 * (h : ℕ) + 2 * i + l = j + 2 then M2.coupCoeff q a h i * Ecoef W' B h l else 0 := by
  have hR : ∀ i ∈ Finset.range (j + 3), (∑ l ∈ Finset.range (j + 3),
      if 2 * (h : ℕ) + 2 * i + l = j + 2 then M2.coupCoeff q a h i * Ecoef W' B h l else 0) =
      if 2 * (h : ℕ) + 2 * i ≤ j + 2 then
        M2.coupCoeff q a h i * Ecoef W' B h (j + 2 - (2 * (h : ℕ) + 2 * i)) else 0 :=
    fun i _ => sum_range_add_eq (j + 2) _ _
  rw [Finset.sum_congr rfl hR]
  split_ifs with hh
  · have hg : ContDiffAt ℝ ((j + 2 - 2 * (h : ℕ) : ℕ) : WithTop ℕ∞)
        (fun s : ℝ => (W' h).diff 1 (expField (s • (B : Link ℤ → Lie N)))) 0 :=
      (YMFlow.Lib.Series.diff_contDiff (W' h) B).contDiffAt.of_le
        (WithTop.coe_le_coe.2 (le_top : ((j + 2 - 2 * (h : ℕ) : ℕ) : ℕ∞) ≤ ⊤))
    rw [YMFlow.Lib.Taylor.taylorCoeff_mul_JetForm (coupling_contDiffAt q a h _) hg]
    simp only [taylorCoeff_coupling, YMFlow.Lib.Series.taylorCoeff_action]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [ite_mul, zero_mul, Nat.succ_eq_add_one]
    rw [sum_range_even (j + 2 - 2 * h) (j + 2) (by omega)
      (fun i l => M2.coupCoeff q a h i *
        ((l.factorial : ℝ)⁻¹ * (actionForms W' h l).evalFin (fun _ => B)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 2 * i ≤ j + 2 - 2 * (h : ℕ)
    · have he : j + 2 - 2 * (h : ℕ) - 2 * i = j + 2 - (2 * (h : ℕ) + 2 * i) := by omega
      rw [if_pos hi, if_pos (by omega), Ecoef, he]
    · rw [if_neg hi, if_neg (by omega)]
  · exact (Finset.sum_eq_zero fun i _ => if_neg (by omega)).symm

/-- **The function form** (`PartValue`). -/
theorem partValue : M2.JetForm.PartValue N := by
  intro q c Cj a W' j B
  unfold reproducedCoeff
  refine (Finset.sum_congr rfl (fun h _ => YMFlow.Lib.Taylor.term_eq_JetForm a W' j B h)).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun h => ∑ i ∈ Finset.range (j + 3), ∑ l ∈ Finset.range (j + 3),
    if 2 * h + 2 * i + l = j + 2 then M2.coupCoeff q a h i * Ecoef W' B h l else 0) (q + 1)]
  rw [Finset.sum_congr rfl (fun l _ => jet_term_eq a W' j l B)]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_comm

/-- **The coefficient forms** (`PartCoeff`). -/
theorem partCoeff : M2.JetForm.PartCoeff N := by
  intro q c Cj a W' j l es Xs
  set J : (m : ℕ) → Form N m := fun m => M2.jetComb q a (actionForms W') j m with hJ
  let p : FormalMultilinearSeries ℝ (Fin l → ℝ) ℝ := fun m =>
    if m < j + 3 then ((m.factorial : ℝ)⁻¹) • MF (J m) es Xs else 0
  have hp : ∀ m, j + 3 ≤ m → p m = 0 := fun m hm => if_neg (by omega)
  have hf : (fun t => reproducedCoeff a W' j (Bt es Xs t)) = p.sum := by
    funext t
    rw [partValue q c Cj a W' j (Bt es Xs t), p.sum_of_finite hp,
      FormalMultilinearSeries.partialSum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [p, if_pos (Finset.mem_range.1 hm), smul_apply, smul_eq_mul]
    rw [← evalFin_Bt]
  have hfc : finCoeff (reproducedCoeff a W' j) l es Xs =
      iteratedFDeriv ℝ l (fun t => reproducedCoeff a W' j (Bt es Xs t)) 0
        (fun i => Pi.single i 1) := rfl
  rw [hfc, hf, ((p.hasFiniteFPowerSeriesOnBall_of_finite hp).toHasFPowerSeriesOnBall
    ).iteratedFDeriv_eq_sum_of_completeSpace]
  by_cases hl : l < j + 3
  · simp only [p, if_pos hl, smul_apply, smul_eq_mul, MF_apply]
    have hσ : ∀ σ : Equiv.Perm (Fin l), (∑ τ : Fin l → Fin l, J l (es ∘ τ) (Xs ∘ τ) *
        ∏ k, (Pi.single (σ k) (1 : ℝ) : Fin l → ℝ) (τ k)) = J l es Xs := by
      intro σ
      rw [Fintype.sum_eq_single (⇑σ)]
      · rw [hJ]
        simp only [Pi.single_eq_same, Finset.prod_const_one, mul_one]
        exact jetComb_perm a W' j l σ es Xs
      · intro τ hτ
        have : ∃ k, τ k ≠ σ k := by
          by_contra hc
          push Not at hc
          exact hτ (funext hc)
        obtain ⟨k, hk⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (Pi.single_eq_of_ne hk 1), mul_zero]
    simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    have : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l)
    field_simp
    rfl
  · simp only [p, if_neg hl, zero_apply, Finset.sum_const_zero]
    rw [M2.jetComb, if_neg (by omega)]
    rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem atLink_smul_add (e : Link ℤ) (Y : Lie N) (U : Field ℤ (SU N)) (s₀ σ : ℝ) :
    expMul ((s₀ + σ) • atLink e Y) U = expMul (σ • atLink e Y) (expMul (s₀ • atLink e Y) U) := by
  funext l
  simp only [expMul, Pi.smul_apply]
  rw [YMFlow.Lib.Torus.expSU_add_smul, mul_assoc]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem gterm_hasDerivAt' (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (hd : DependsOn f (S : Set (Link ℤ)))
    (hf : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S) (p : Pt ℤ) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => f (translate p (expMul (s • atLink e Y) U)) - f (translate p U))
      (gterm f S p (expMul (s₀ • atLink e Y) U) e Y) s₀ := by
  have h := gterm_hasDerivAt f S hd hf p (expMul (s₀ • atLink e Y) U) e Y
  have h2 : HasDerivAt (fun σ : ℝ => f (translate p (expMul (σ • atLink e Y) (expMul (s₀ • atLink e Y) U))))
      (gterm f S p (expMul (s₀ • atLink e Y) U) e Y) (s₀ - s₀) := by
    rw [sub_self]; exact h
  have h3 := (HasDerivAt.comp_sub_const s₀ s₀ h2).sub_const (f (translate p U))
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only
  rw [← YMFlow.Lib.Taylor.atLink_smul_add, add_sub_cancel]

/-- **The first derivative of `W.diff`** is the sum of the first derivatives of the terms. -/
theorem hasDerivAt_diff (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N) :
    HasDerivAt (fun s : ℝ => W.diff U (expMul (s • atLink e Y) U))
      (∑' q : Pt ℤ × Finset (Link ℤ), gterm (W.a q.2) q.2 q.1 U e Y) 0 := by
  have hu : Summable fun q => wq W 1 0 e q * ‖Y‖ := (summable_wq W 1 0 e).mul_right _
  have hg0 : Summable fun q : Pt ℤ × Finset (Link ℤ) =>
      W.a q.2 (translate q.1 (expMul ((0 : ℝ) • atLink e Y) U)) - W.a q.2 (translate q.1 U) := by
    have : ∀ q : Pt ℤ × Finset (Link ℤ),
        W.a q.2 (translate q.1 (expMul ((0 : ℝ) • atLink e Y) U)) - W.a q.2 (translate q.1 U) = 0 := by
      intro q
      have h0 : expMul ((0 : ℝ) • atLink e Y) U = U := by funext l; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
      rw [h0, sub_self]
    simp only [this]
    exact summable_zero
  have h1 := hasDerivAt_tsum hu (fun q s => gterm_hasDerivAt' (W.a q.2) q.2 (W.dep q.2) (W.smooth q.2) q.1 U e Y s)
    (fun q s => by rw [Real.norm_eq_abs]; exact abs_gterm_W W _ e Y q) hg0 (0 : ℝ)
  have h0 : expMul ((0 : ℝ) • atLink e Y) U = U := by funext l; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
  rw [h0] at h1
  exact h1

end YMFlow.Lib.Taylor
