module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Topology.MetricSpace.Contracting
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Statements.OneStep
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart10
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor24
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Taylor.Taylor27

/-!
# YMFlow.Lib.Taylor.Taylor28

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CriticalField.Brk`
- `YMFlow.M2.Proofs.CritField.Inst.ZMain`
- `YMFlow.M2.Proofs.CriticalField.HD`
- `YMFlow.M2.Proofs.HSForm.Dense`
- `YMFlow.M2.Proofs.TorusMoment.ZChart`
- `YMFlow.M2.Proofs.BypartsP.LamD`
- `YMFlow.M2.Proofs.CriticalField.One`
- `YMFlow.M2.Proofs.TorusMoment.SbarW`
- `YMFlow.M2.Proofs.CriticalField.Hyp`
- `YMFlow.M2.Proofs.CriticalField.Coord`
- `YMFlow.M2.Proofs.CriticalField.GCl`
- `YMFlow.M2.Proofs.CovOps.SymC`
- `YMFlow.M2.Proofs.CriticalField.Rep2`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The first derivatives of the W-terms in a direction of polynomial growth are summable. -/
theorem summable_lin_W (W : LocalTerms N c Cj) (e : Link ℤ) (Y : Lie N) {d : Field ℤ (Lie N)} {M : ℝ} {n : ℕ}
    (hM0 : 0 ≤ M) (hd : ∀ l : Link ℤ, ‖d l‖ ≤ M * (1 + (pdist l.1 0 : ℝ)) ^ n) :
    Summable fun q : Pt ℤ × Finset (Link ℤ) =>
      fderiv ℝ (phiT (W.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0 (rB q.2 q.1 d) := by
  obtain ⟨Cw, hCw, hφ'⟩ := phi_bound (N := N) (c := c) (Cj := Cj) 1
  refine Summable.of_norm_bounded (((summable_wq W (1 + 1) (4 * (1 + 1) + n) e).mul_left
    (Cw * ‖Y‖ * (M * (1 + (pdist e.1 0 : ℝ)) ^ n)))) fun q => ?_
  have hpe : (0 : ℝ) ≤ pdist e.1 0 := Nat.cast_nonneg _
  have hdO : (0 : ℝ) ≤ dOrigin q.2 := Nat.cast_nonneg _
  have h1 := (hφ' W e Y q 1 le_rfl).2
  rw [norm_iteratedFDeriv_one] at h1
  refine ((fderiv ℝ (phiT (W.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0).le_opNorm _).trans ?_
  have hw0 := wq_nonneg W (1 + 1) (4 * (1 + 1)) e q
  by_cases hin : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2
  · have hP1 : 1 ≤ (1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ)) := by nlinarith
    have hrB : ‖rB q.2 q.1 d‖ ≤ M * ((1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ))) ^ n := by
      refine norm_rB_le _ _ _ (mul_nonneg hM0 (by positivity)) fun l hl => ?_
      have h2 : pdist (l.1 + q.1) e.1 ≤ dOrigin q.2 := by
        rw [YMFlow.Lib.LatticeSym.pdist_comm']
        exact YMFlow.Lib.Taylor.pdist_le_of_mem_CriticalField (p := q.1) (f := ((l.1 + q.1, l.2) : Link ℤ)) hin (by simpa using hl)
      have h3 := YMFlow.Lib.LatticeSym.pdist_triangle (l.1 + q.1) e.1 0
      have h3' : (pdist (l.1 + q.1) 0 : ℝ) ≤ pdist e.1 0 + dOrigin q.2 := by
        have : (pdist (l.1 + q.1) 0 : ℝ) ≤ (pdist (l.1 + q.1) e.1 : ℝ) + pdist e.1 0 := by exact_mod_cast h3
        have h2' : (pdist (l.1 + q.1) e.1 : ℝ) ≤ dOrigin q.2 := by exact_mod_cast h2
        linarith
      refine (hd _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) hM0)
      nlinarith
    have hwq : wq W (1 + 1) (4 * (1 + 1) + n) e q =
        wq W (1 + 1) (4 * (1 + 1)) e q * (1 + (dOrigin q.2 : ℝ)) ^ n := by
      simp only [wq, if_pos hin, pow_add]; ring
    rw [hwq]
    calc ‖fderiv ℝ (phiT (W.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0‖ * ‖rB q.2 q.1 d‖
        ≤ (Cw * ‖Y‖ * wq W (1 + 1) (4 * (1 + 1)) e q) *
            (M * ((1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ))) ^ n) :=
          mul_le_mul h1 hrB (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  · have hwq0 : wq W (1 + 1) (4 * (1 + 1)) e q = 0 := if_neg hin
    rw [hwq0, mul_zero] at h1
    have h0 : ‖fderiv ℝ (phiT (W.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0‖ = 0 :=
      le_antisymm h1 (norm_nonneg (fderiv ℝ (phiT (W.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0))
    rw [h0, zero_mul]
    have := wq_nonneg W (1 + 1) (4 * (1 + 1) + n) e q
    positivity

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : YMFlow.Lib.Critical.SUFacts N c₁} {W0 : LocalAction N c Cj} {D : YMFlow.Lib.Critical.JetC K h}
  {η CG cM r ρB : ℝ} {M Γ : (YMFlow.Lib.Critical.LZ K).Fr → (YMFlow.Lib.Critical.LZ K).Fr → ℝ}

/-- A lower bound on all finite sets of coordinates is `HessGe`. -/
theorem hessGe_of {b : ℕ} {H : FreeLinkZ b N → FreeLinkZ b N → ℝ} {cH : ℝ}
    (hH : ∀ (s : Finset (FreeLinkZ b N)) (x : FreeLinkZ b N → ℝ),
      cH * ∑ p ∈ s, x p ^ 2 ≤ ∑ p ∈ s, ∑ p' ∈ s, x p * H p p' * x p') : YMFlow.M2.HessGe H cH := fun a => hH a.support a

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The coordinates `⟨u_α, d_e⟩` of a field. -/
def dcf (d : Field ℤ (Lie N)) (x : Link ℤ × LieIdx N) : ℝ := inner ℝ (lieBasis N x.2) (d x.1)

theorem abs_dcf_le (d : Field ℤ (Lie N)) (x : Link ℤ × LieIdx N) : |dcf d x| ≤ ‖d x.1‖ := by
  unfold dcf
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).orthonormal.1 x.2, one_mul]

/-- The links of the translate `S + p`, with the indices. -/
def imgL (S : Finset (Link ℤ)) (p : Pt ℤ) : Finset (Link ℤ × LieIdx N) :=
  (Finset.univ : Finset (S × LieIdx N)).image fun z => (((z.1.1.1 + p, z.1.1.2) : Link ℤ), z.2)

theorem mem_imgL {S : Finset (Link ℤ)} {p : Pt ℤ} {x : Link ℤ × LieIdx N}
    (h : ((x.1.1 - p, x.1.2) : Link ℤ) ∈ S) : x ∈ imgL S p := by
  refine Finset.mem_image.2 ⟨(⟨_, h⟩, x.2), Finset.mem_univ _, ?_⟩
  simp

theorem card_imgL_le (S : Finset (Link ℤ)) (p : Pt ℤ) :
    ((imgL (N := N) S p).card : ℝ) ≤ S.card * Fintype.card (LieIdx N) := by
  have h := Finset.card_image_le (s := (Finset.univ : Finset (S × LieIdx N)))
    (f := fun z => (((z.1.1.1 + p, z.1.1.2) : Link ℤ), z.2))
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe] at h
  exact_mod_cast h

/-- `rB_{S,p} d` as the sum of its coordinates. -/
theorem rB_eq_sum (S : Finset (Link ℤ)) (p : Pt ℤ) (d : Field ℤ (Lie N)) :
    ∑ z : S × LieIdx N, dcf d (((z.1.1.1 + p, z.1.1.2) : Link ℤ), z.2) •
      rv S p ((z.1.1.1 + p, z.1.1.2) : Link ℤ) (lieBasis N z.2) = rB S p d := by
  funext l₀
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l₀]
  · simp only [Pi.smul_apply, rv, rB, atLink, Pi.single_eq_same, dcf]
    exact (lieBasis N).sum_repr' _
  · intro l _ hl
    refine Finset.sum_eq_zero fun α _ => ?_
    have hne : ((l₀.1.1 + p, l₀.1.2) : Link ℤ) ≠ ((l.1.1 + p, l.1.2) : Link ℤ) := by
      intro h
      apply hl
      apply Subtype.ext
      simp only [Prod.mk.injEq, add_left_inj] at h
      exact (Prod.ext h.1 h.2).symm
    simp only [Pi.smul_apply, rv, rB, atLink, Pi.single_apply, hne, if_false, smul_zero]
  · intro h; exact absurd (Finset.mem_univ l₀) h

/-- **One term contracted with a field.** -/
theorem term_contract (S : Finset (Link ℤ)) (p : Pt ℤ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => S → Lie N) ℝ) (v : S → Lie N) (d : Field ℤ (Lie N)) :
    Summable (fun x : Link ℤ × LieIdx N => T ![v, rv S p x.1 (lieBasis N x.2)] * dcf d x) ∧
    ∑' x : Link ℤ × LieIdx N, T ![v, rv S p x.1 (lieBasis N x.2)] * dcf d x = T ![v, rB S p d] := by
  have hz : ∀ x ∉ imgL (N := N) S p, T ![v, rv S p x.1 (lieBasis N x.2)] * dcf d x = 0 := by
    intro x hx
    have h0 : rv S p x.1 (lieBasis N x.2) = 0 := rv_eq_zero _ _ _ _ fun h => hx (mem_imgL h)
    rw [h0]
    have : T ![v, 0] = 0 := T.map_coord_zero (1 : Fin 2) (by simp)
    rw [this, zero_mul]
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz, imgL, Finset.sum_image]
  · set Tv : (S → Lie N) →L[ℝ] ℝ := T.toContinuousLinearMap ![v, 0] 1 with hTv
    have hT : ∀ w, T ![v, w] = Tv w := fun w => by
      rw [hTv, ContinuousMultilinearMap.toContinuousLinearMap_apply]
      congr 1
      funext j; fin_cases j <;> rfl
    simp only [hT]
    rw [← rB_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  · intro z _ z' _ h
    simp only [Prod.mk.injEq, add_left_inj] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact Prod.ext (Subtype.ext (Prod.ext h1 h2)) h3

theorem abs_T2_le {S : Type} [Fintype S] (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => S → Lie N) ℝ)
    (a b : S → Lie N) : |T ![a, b]| ≤ ‖T‖ * ‖a‖ * ‖b‖ := by
  rw [← Real.norm_eq_abs]
  refine (T.le_opNorm ![a, b]).trans (le_of_eq ?_)
  rw [Fin.prod_univ_two, mul_assoc]
  rfl

theorem norm_rv_basis_le (S : Finset (Link ℤ)) (p : Pt ℤ) (e : Link ℤ) (α : LieIdx N) :
    ‖rv S p e (lieBasis N α)‖ ≤ 1 :=
  (norm_rv_le S p e _).trans (le_of_eq ((lieBasis N).orthonormal.1 α))

/-- The W-part of the contraction: the exchange of the sums. -/
theorem contract_W (W : LocalTerms N c Cj) (e : Link ℤ) (v : Lie N) (hv : ‖v‖ ≤ 1)
    (d : Field ℤ (Lie N)) {M : ℝ} {n : ℕ} (hM0 : 0 ≤ M) (hd : ∀ l, ‖d l‖ ≤ M * (1 + (pdist l.1 0 : ℝ)) ^ n) :
    Summable (fun x : Link ℤ × LieIdx N => (∑' q : Pt ℤ × Finset (Link ℤ),
      iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0 ![rv q.2 q.1 e v, rv q.2 q.1 x.1 (lieBasis N x.2)]) * dcf d x) ∧
    ∑' x : Link ℤ × LieIdx N, (∑' q : Pt ℤ × Finset (Link ℤ),
      iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0 ![rv q.2 q.1 e v, rv q.2 q.1 x.1 (lieBasis N x.2)]) * dcf d x =
    ∑' q : Pt ℤ × Finset (Link ℤ), iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0 ![rv q.2 q.1 e v, rB q.2 q.1 d] := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := wterm_bound (N := N) (c := c) (Cj := Cj) 0 2
  have hT : ∀ q : Pt ℤ × Finset (Link ℤ), ‖iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0‖ ≤
      C * ((1 + (dOrigin q.2 : ℝ)) ^ (4 * (0 + 2)) * (cNorm (W.a q.2) q.2 (0 + 2)).toReal) := by
    intro q
    have h := (hb W q.2 1 ![] 0 (by rw [norm_zero]; exact hδ) 2 le_rfl).2
    rw [phiT_nil] at h
    simpa using h
  set F : Pt ℤ × Finset (Link ℤ) → Link ℤ × LieIdx N → ℝ := fun q x =>
    iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0 ![rv q.2 q.1 e v, rv q.2 q.1 x.1 (lieBasis N x.2)] * dcf d x
    with hFd
  set Cc : ℝ := C * M * (1 + (pdist e.1 0 : ℝ)) ^ n with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  set G : Pt ℤ × Finset (Link ℤ) → Link ℤ × LieIdx N → ℝ := fun q x =>
    Cc * wq W (0 + 2) (4 * (0 + 2) + n) e q * (if x ∈ imgL (N := N) q.2 q.1 then 1 else 0) with hGd
  have hG0 : ∀ q x, 0 ≤ G q x := fun q x => by
    have := wq_nonneg W (0 + 2) (4 * (0 + 2) + n) e q
    simp only [hGd]; split_ifs <;> positivity
  have hFG : ∀ q x, |F q x| ≤ G q x := by
    intro q x
    by_cases hx : ((x.1.1 - q.1, x.1.2) : Link ℤ) ∈ q.2
    · by_cases he : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2
      · have hxi : x ∈ imgL (N := N) q.2 q.1 := mem_imgL hx
        have hwq : wq W (0 + 2) (4 * (0 + 2) + n) e q = (1 + (dOrigin q.2 : ℝ)) ^ (4 * (0 + 2)) *
            (cNorm (W.a q.2) q.2 (0 + 2)).toReal * (1 + (dOrigin q.2 : ℝ)) ^ n := by
          simp only [wq, if_pos he, pow_add]; ring
        simp only [hFd, hGd, if_pos hxi, mul_one, hwq]
        rw [abs_mul]
        have h1 := abs_T2_le (iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0) (rv q.2 q.1 e v)
          (rv q.2 q.1 x.1 (lieBasis N x.2))
        have h2 : ‖rv q.2 q.1 e v‖ ≤ 1 := (norm_rv_le _ _ _ _).trans hv
        have h3 := norm_rv_basis_le q.2 q.1 x.1 x.2
        have hpe : (0 : ℝ) ≤ pdist e.1 0 := Nat.cast_nonneg _
        have hdO : (0 : ℝ) ≤ dOrigin q.2 := Nat.cast_nonneg _
        have h4 : |dcf d x| ≤ M * ((1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ))) ^ n := by
          refine (abs_dcf_le d x).trans ((hd x.1).trans (mul_le_mul_of_nonneg_left ?_ hM0))
          refine pow_le_pow_left₀ (by positivity) ?_ n
          have h5 : pdist x.1.1 e.1 ≤ dOrigin q.2 := YMFlow.Lib.Taylor.pdist_le_of_mem_CriticalField hx he
          have h6 := YMFlow.Lib.LatticeSym.pdist_triangle x.1.1 e.1 0
          have h7 : (pdist x.1.1 0 : ℝ) ≤ pdist e.1 0 + dOrigin q.2 := by
            have : (pdist x.1.1 0 : ℝ) ≤ (pdist x.1.1 e.1 : ℝ) + pdist e.1 0 := by exact_mod_cast h6
            have h5' : (pdist x.1.1 e.1 : ℝ) ≤ dOrigin q.2 := by exact_mod_cast h5
            linarith
          nlinarith
        have hTq := hT q
        have hTn : 0 ≤ ‖iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0‖ := norm_nonneg _
        calc |iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0 ![rv q.2 q.1 e v, rv q.2 q.1 x.1 (lieBasis N x.2)]| *
              |dcf d x|
            ≤ (‖iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0‖ * 1 * 1) *
                (M * ((1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ))) ^ n) := by
              refine mul_le_mul (h1.trans ?_) h4 (abs_nonneg _) (by positivity)
              gcongr
          _ ≤ (C * ((1 + (dOrigin q.2 : ℝ)) ^ (4 * (0 + 2)) * (cNorm (W.a q.2) q.2 (0 + 2)).toReal)) *
                (M * ((1 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin q.2 : ℝ))) ^ n) := by
              rw [mul_one, mul_one]; gcongr
          _ = _ := by rw [hCc, mul_pow]; ring
      · have h0 : rv q.2 q.1 e v = 0 := rv_eq_zero _ _ _ _ he
        have : iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0 ![0, rv q.2 q.1 x.1 (lieBasis N x.2)] = 0 :=
          (iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0).map_coord_zero (0 : Fin 2) (by simp)
        simp only [hFd, h0, this, zero_mul, abs_zero]
        exact hG0 q x
    · have h0 : rv q.2 q.1 x.1 (lieBasis N x.2) = 0 := rv_eq_zero _ _ _ _ hx
      have : iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0 ![rv q.2 q.1 e v, 0] = 0 :=
        (iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0).map_coord_zero (1 : Fin 2) (by simp)
      simp only [hFd, h0, this, zero_mul, abs_zero]
      exact hG0 q x
  -- the summability of the majorant
  have hGin : ∀ q, Summable (G q) ∧ ∑' x, G q x ≤ Cc * (64 * Fintype.card (LieIdx N)) *
      wq W (0 + 2) (4 * (0 + 2) + n + 4) e q := by
    intro q
    have hz : ∀ x ∉ imgL (N := N) q.2 q.1, G q x = 0 := fun x hx => by simp [hGd, hx]
    refine ⟨summable_of_ne_finset_zero hz, ?_⟩
    rw [tsum_eq_sum hz]
    have hs : ∑ x ∈ imgL (N := N) q.2 q.1, G q x =
        (imgL (N := N) q.2 q.1).card * (Cc * wq W (0 + 2) (4 * (0 + 2) + n) e q) := by
      rw [Finset.sum_congr rfl (g := fun _ => Cc * wq W (0 + 2) (4 * (0 + 2) + n) e q)
        fun x hx => by simp only [hGd, if_pos hx, mul_one], Finset.sum_const, nsmul_eq_mul]
    rw [hs]
    have hw0 := wq_nonneg W (0 + 2) (4 * (0 + 2) + n) e q
    have hcard := card_imgL_le (N := N) q.2 q.1
    have hball := YMFlow.Lib.Graphs.card_le_ball_CriticalField q.2
    by_cases he : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2
    · have hwq : wq W (0 + 2) (4 * (0 + 2) + n + 4) e q =
          wq W (0 + 2) (4 * (0 + 2) + n) e q * (1 + (dOrigin q.2 : ℝ)) ^ 4 := by
        simp only [wq, if_pos he, pow_add]; ring
      rw [hwq]
      have hk : (0 : ℝ) ≤ Fintype.card (LieIdx N) := Nat.cast_nonneg _
      calc ((imgL (N := N) q.2 q.1).card : ℝ) * (Cc * wq W (0 + 2) (4 * (0 + 2) + n) e q)
          ≤ (64 * (1 + (dOrigin q.2 : ℝ)) ^ 4 * Fintype.card (LieIdx N)) *
              (Cc * wq W (0 + 2) (4 * (0 + 2) + n) e q) := by
            refine mul_le_mul_of_nonneg_right (hcard.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right hball hk
        _ = _ := by ring
    · have hwq0 : wq W (0 + 2) (4 * (0 + 2) + n) e q = 0 := if_neg he
      rw [hwq0, mul_zero, mul_zero]
      have := wq_nonneg W (0 + 2) (4 * (0 + 2) + n + 4) e q
      positivity
  have hGs : Summable (Function.uncurry G) := by
    refine (summable_prod_of_nonneg fun z => hG0 z.1 z.2).2 ⟨fun q => (hGin q).1, ?_⟩
    exact Summable.of_nonneg_of_le (fun q => tsum_nonneg fun x => hG0 q x) (fun q => (hGin q).2)
      ((summable_wq W _ _ e).mul_left _)
  have hFs : Summable (Function.uncurry F) :=
    Summable.of_norm_bounded hGs fun z => by rw [Real.norm_eq_abs]; exact hFG z.1 z.2
  have hrw : (fun x : Link ℤ × LieIdx N => (∑' q : Pt ℤ × Finset (Link ℤ),
      iteratedFDeriv ℝ 2 (chart (W.a q.2) q.2 1) 0 ![rv q.2 q.1 e v, rv q.2 q.1 x.1 (lieBasis N x.2)]) * dcf d x) =
      fun x => ∑' q, F q x := by
    funext x; rw [← tsum_mul_right]
  rw [hrw]
  refine ⟨hFs.prod_symm.prod, ?_⟩
  rw [hFs.tsum_comm]
  exact tsum_congr fun q => (term_contract q.2 q.1 _ _ d).2

theorem rv_SB_eq_zero (K : Construction N ε) (e f : Link ℤ) (Y : Lie N) (hf : f ∉ Fbox e (K.R₀ * K.b)) :
    rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y = 0 := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  refine rv_eq_zero _ _ _ _ fun hin => hf ?_
  have h := (YMFlow.Lib.Misc.mem_ball_iff _ e.2 _).2 hin
  have h' : pdist (e.1 - coarseZ K.b f.1) 0 ≤ K.R₀ * K.b := h
  exact mem_Fbox K.b hb _ e f.1 f.2 _ h' (sub_add_cancel _ _)

/-- The second derivative at the flat field in `e, x` as the sum of the second derivatives of the charts. -/
theorem hess_flat (K : Construction N ε) (W0 : LocalAction N c Cj) (e : Link ℤ) (v : Lie N)
    (x : Link ℤ × LieIdx N) :
    dirDeriv (fun A => PhiDiffZ K W0 1 1 (expMul A 1)) 0 ![e, x.1] ![v, lieBasis N x.2] =
      ∑' q : Pt ℤ × Finset (Link ℤ),
        iteratedFDeriv ℝ 2 (chart (W0.a q.2) q.2 1) 0 ![rv q.2 q.1 e v, rv q.2 q.1 x.1 (lieBasis N x.2)] +
      ∑ f ∈ Fbox e (K.R₀ * K.b), iteratedFDeriv ℝ 2 (chart (gρ K 1 f.2) (YMFlow.Lib.Taylor.XB K) 1) 0
        ![rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e v, rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) x.1 (lieBasis N x.2)] := by
  obtain ⟨δ, C, hδ, -, hb⟩ := wterm_bound (N := N) (c := c) (Cj := Cj) 0 2
  rw [hess_eq K W0 1 1 e x.1 v (lieBasis N x.2) fun f _ => contDiffAt_chart_gρ K f.2 2]
  congr 1
  · refine tsum_congr fun q => ?_
    have hc : ContDiffAt ℝ 2 (chart (W0.a q.2) q.2 (translate q.1 1)) 0 := by
      have h := (hb W0.toLocalTerms q.2 1 ![] 0 (by rw [norm_zero]; exact hδ) 2 le_rfl).1
      rw [phiT_nil] at h
      exact h
    exact hterm_chart (W0.a q.2) q.2 (W0.dep q.2) q.1 1 e x.1 v (lieBasis N x.2) hc
  · have hR : ∀ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox x.1 (K.R₀ * K.b),
        hterm (gρ K ((1 : Field ℤ (SU N)) f) f.2) (coarseZ K.b f.1) 1 e x.1 v (lieBasis N x.2) =
        iteratedFDeriv ℝ 2 (chart (gρ K 1 f.2) (YMFlow.Lib.Taylor.XB K) 1) 0
          ![rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e v, rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) x.1 (lieBasis N x.2)] :=
      fun f _ => hterm_chart (gρ K 1 f.2) (YMFlow.Lib.Taylor.XB K) (dep_gρ K 1 f.2) (coarseZ K.b f.1) 1 e x.1 v
        (lieBasis N x.2) (contDiffAt_chart_gρ K f.2 2)
    rw [Finset.sum_congr rfl hR]
    refine (Finset.sum_subset Finset.subset_union_left fun f _ hf => ?_).symm
    rw [rv_SB_eq_zero K e f v hf]
    exact (iteratedFDeriv ℝ 2 (chart (gρ K 1 f.2) (YMFlow.Lib.Taylor.XB K) 1) 0).map_coord_zero (0 : Fin 2) (by simp)

/-- **The contraction of the Hessian at the flat field** with a field vanishing on the tree. -/
theorem hess_contract (K : Construction N ε) (W0 : LocalAction N c Cj) (e : Link ℤ) (he : ¬ inTree K.b e)
    (α : LieIdx N) (d : Field ℤ (Lie N)) {M : ℝ} {n : ℕ} (hM0 : 0 ≤ M)
    (hd : ∀ l, ‖d l‖ ≤ M * (1 + (pdist l.1 0 : ℝ)) ^ n) (htree : ∀ l, inTree K.b l → d l = 0) :
    ∑' p' : FreeLinkZ K.b N, critHessZ K W0 1 1 ⟨(e, α), he⟩ p' * dcf d p'.1 =
      ∑' q : Pt ℤ × Finset (Link ℤ), iteratedFDeriv ℝ 2 (chart (W0.a q.2) q.2 1) 0
          ![rv q.2 q.1 e (lieBasis N α), rB q.2 q.1 d] +
        ∑ f ∈ Fbox e (K.R₀ * K.b), iteratedFDeriv ℝ 2 (chart (gρ K 1 f.2) (YMFlow.Lib.Taylor.XB K) 1) 0
          ![rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e (lieBasis N α), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) d] := by
  set v := lieBasis N α with hv
  have hv1 : ‖v‖ ≤ 1 := le_of_eq ((lieBasis N).orthonormal.1 α)
  set Hx : Link ℤ × LieIdx N → ℝ := fun x =>
    dirDeriv (fun A => PhiDiffZ K W0 1 1 (expMul A 1)) 0 ![e, x.1] ![v, lieBasis N x.2] with hHx
  have h1 : ∑' p' : FreeLinkZ K.b N, critHessZ K W0 1 1 ⟨(e, α), he⟩ p' * dcf d p'.1 =
      ∑' x : Link ℤ × LieIdx N, Hx x * dcf d x := by
    have hs : Function.support (fun x => Hx x * dcf d x) ⊆ {x : Link ℤ × LieIdx N | ¬ inTree K.b x.1} := by
      intro x hx
      by_contra ht
      simp only [Set.mem_setOf_eq, not_not] at ht
      apply hx
      simp only [dcf, htree x.1 ht, inner_zero_right, mul_zero]
    exact tsum_subtype_eq_of_support_subset hs
  rw [h1]
  obtain ⟨hWs, hWe⟩ := contract_W W0.toLocalTerms e v hv1 d hM0 hd
  have hRs : ∀ f ∈ Fbox e (K.R₀ * K.b), Summable (fun x : Link ℤ × LieIdx N =>
      iteratedFDeriv ℝ 2 (chart (gρ K 1 f.2) (YMFlow.Lib.Taylor.XB K) 1) 0
        ![rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e v, rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) x.1 (lieBasis N x.2)] * dcf d x) :=
    fun f _ => (term_contract (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) _ _ d).1
  have hsplit : (fun x => Hx x * dcf d x) = fun x =>
      (∑' q : Pt ℤ × Finset (Link ℤ),
        iteratedFDeriv ℝ 2 (chart (W0.a q.2) q.2 1) 0 ![rv q.2 q.1 e v, rv q.2 q.1 x.1 (lieBasis N x.2)]) *
          dcf d x +
      ∑ f ∈ Fbox e (K.R₀ * K.b), iteratedFDeriv ℝ 2 (chart (gρ K 1 f.2) (YMFlow.Lib.Taylor.XB K) 1) 0
        ![rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e v, rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) x.1 (lieBasis N x.2)] * dcf d x := by
    funext x
    rw [hHx]
    simp only
    rw [hess_flat K W0 e v x, add_mul, Finset.sum_mul]
  rw [hsplit, hWs.tsum_add (summable_sum hRs), hWe, Summable.tsum_finsetSum hRs]
  congr 1
  exact Finset.sum_congr rfl fun f _ => (term_contract (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) _ _ d).2

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inFd_add {μ : Measure (ι → SU N)} [IsFiniteMeasure μ] {Z Z' : (ι → SU N) → (ι → Lie N)}
    (h : HS.InFd μ Z) (h' : HS.InFd μ Z') : HS.InFd μ (Z + Z') := by
  obtain ⟨hm, hZ, ⟨g, hd⟩, ⟨G, he, hG⟩⟩ := h
  obtain ⟨hm', hZ', ⟨g', hd'⟩, ⟨G', he', hG'⟩⟩ := h'
  exact ⟨hm.add hm', hZ.add hZ', ⟨g + g', isDiv_add hd hd'⟩, ⟨G + G', isExt_add he he', hG.add hG'⟩⟩

theorem inFd_smul {μ : Measure (ι → SU N)} (r : ℝ) {Z : (ι → SU N) → (ι → Lie N)}
    (h : HS.InFd μ Z) : HS.InFd μ (r • Z) := by
  obtain ⟨hm, hZ, ⟨g, hd⟩, ⟨G, he, hG⟩⟩ := h
  exact ⟨hm.const_smul r, hZ.const_smul r, ⟨r • g, isDiv_smul r hd⟩,
    ⟨r • G, isExt_smul r he, hG.const_smul r⟩⟩

theorem inFd_zero (μ : Measure (ι → SU N)) : HS.InFd μ (0 : (ι → SU N) → (ι → Lie N)) :=
  ⟨measurable_const, MemLp.zero, ⟨0, isDiv_zero μ⟩, ⟨0, isExt_zero, MemLp.zero⟩⟩

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}

/-- `X δ_e` read on the links of `Z`. -/
def atZ (Z : Finset (Link ℤ)) (e : Link ℤ) (X : Lie N) : Z → Lie N := fun l => atLink e X l.1

/-- The slice `t ↦ Σ_i t_i X_i δ_{e_i}` read on the links of `Z`. -/
def sliceZ (Z : Finset (Link ℤ)) {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    (Fin k → ℝ) →L[ℝ] (Z → Lie N) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (atZ Z (es i) (Xs i))

theorem sliceZ_apply (Z : Finset (Link ℤ)) {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N)
    (t : Fin k → ℝ) : sliceZ Z es Xs t = ∑ i, t i • atZ Z (es i) (Xs i) := by
  simp [sliceZ]

theorem slice_eq {g : Field ℤ (SU N) → ℝ} {Z : Finset (Link ℤ)} (hg : DependsOn g (Z : Set (Link ℤ)))
    {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (t : Fin k → ℝ) :
    g (expField (0 + ∑ i, t i • atLink (es i) (Xs i))) = chart g Z 1 (sliceZ Z es Xs t) := by
  unfold chart
  refine hg _ _ fun l hl => ?_
  have hl' : l ∈ Z := Finset.mem_coe.1 hl
  rw [sliceZ_apply]
  simp [expMul, expField, extendZero, hl', atZ, Finset.sum_apply]

theorem slice_fun_eq {g : Field ℤ (SU N) → ℝ} {Z : Finset (Link ℤ)} (hg : DependsOn g (Z : Set (Link ℤ)))
    {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    (fun t : Fin k → ℝ => g (expField (0 + ∑ i, t i • atLink (es i) (Xs i)))) =
      chart g Z 1 ∘ sliceZ Z es Xs := by
  funext t; exact slice_eq hg es Xs t

theorem smoothSlicesAt_of {g : Field ℤ (SU N) → ℝ} {Z : Finset (Link ℤ)}
    (hg : DependsOn g (Z : Set (Link ℤ))) (hk : ContDiffAt ℝ 2 (chart g Z 1) 0) :
    SmoothSlicesAt 2 (fun A => g (expField A)) 0 := by
  intro k es Xs
  rw [slice_fun_eq hg es Xs]
  have h0 : ContDiffAt ℝ 2 (chart g Z 1) (sliceZ Z es Xs 0) := by rw [map_zero]; exact hk
  exact h0.comp 0 (sliceZ Z es Xs).contDiff.contDiffAt

theorem dirDeriv_eq {g : Field ℤ (SU N) → ℝ} {Z : Finset (Link ℤ)}
    (hg : DependsOn g (Z : Set (Link ℤ))) (hk : ContDiffAt ℝ 2 (chart g Z 1) 0)
    (e e' : Link ℤ) (X Y : Lie N) :
    dirDeriv (fun A => g (expField A)) 0 ![e, e'] ![X, Y] =
      iteratedFDeriv ℝ 2 (chart g Z 1) 0 ![atZ Z e X, atZ Z e' Y] := by
  unfold dirDeriv
  rw [slice_fun_eq hg]
  have h0 : ContDiffAt ℝ (2 : ℕ) (chart g Z 1) (sliceZ Z ![e, e'] ![X, Y] 0) := by
    rw [map_zero]; exact hk
  rw [YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at _ h0 le_rfl, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  rw [sliceZ_apply]
  fin_cases i <;> simp [Pi.single_apply]

/-- `Ad_V` on the coordinates of `Z`. -/
def adZ (Z : Finset (Link ℤ)) (V : SU N) : (Z → Lie N) →L[ℝ] (Z → Lie N) :=
  ContinuousLinearMap.pi fun l => (YMFlow.Lib.SUChart.adL V).comp (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Z => Lie N) l)

theorem adZ_apply (Z : Finset (Link ℤ)) (V : SU N) (a : Z → Lie N) (l : Z) :
    adZ Z V a l = adSU V (a l) := rfl

theorem chart_adZ {g : Field ℤ (SU N) → ℝ} (Z : Finset (Link ℤ))
    (hconj : ∀ (V : SU N) U, g (gaugeAct (fun _ => V) U) = g U) (V : SU N) (a : Z → Lie N) :
    chart g Z 1 (adZ Z V a) = chart g Z 1 a := by
  unfold chart
  rw [← hconj V (expMul (extendZero Z a) 1)]
  congr 1
  funext l
  simp only [expMul, gaugeAct, extendZero, Pi.one_apply, mul_one]
  split_ifs with h
  · rw [adZ_apply, YMFlow.Lib.SUChart.expSU_adSU]
  · simp only [YMFlow.Lib.SUChart.expSU_zero', mul_one, mul_inv_cancel]

theorem atZ_adZ (Z : Finset (Link ℤ)) (V : SU N) (e : Link ℤ) (X : Lie N) :
    atZ Z e (adSU V X) = adZ Z V (atZ Z e X) := by
  funext l
  rw [adZ_apply]
  simp only [atZ, atLink, Pi.single_apply]
  split_ifs
  · rfl
  · exact (YMFlow.Lib.SUChart.adSU_zero V).symm

/-- `atZ` as a linear map of the Lie algebra. -/
def atZL (Z : Finset (Link ℤ)) (e : Link ℤ) : Lie N →ₗ[ℝ] (Z → Lie N) where
  toFun X := atZ Z e X
  map_add' X Y := by funext l; simp [atZ, atLink, Pi.single_apply]; split_ifs <;> simp
  map_smul' r X := by funext l; simp [atZ, atLink, Pi.single_apply]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Metric
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

theorem contDiff_add_atLink {L : ℕ+} (A : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    ContDiff ℝ 1 (fun Y : Lie N => A + atLink e Y) := by
  refine contDiff_const.add ?_
  unfold atLink
  refine contDiff_pi.2 fun f => ?_
  by_cases hf : f = e
  · subst hf; simp only [Pi.single_eq_same]; exact contDiff_id
  · simpa [Pi.single_apply, hf] using contDiff_const

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_sum_atLink_le {n : ℕ} (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) (τ : Fin n → ℝ) (f : Link ℤ) :
    ‖(∑ i, τ i • atLink (fs i) (Ys i)) f‖ ≤ ‖τ‖ * ∑ i, ‖Ys i‖ := by
  rw [Finset.sum_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Pi.smul_apply, norm_smul]
  refine mul_le_mul (norm_le_pi_norm τ i) ?_ (norm_nonneg _) (norm_nonneg _)
  simp only [atLink, Pi.single_apply]
  split_ifs
  · rfl
  · rw [norm_zero]; exact norm_nonneg _

/-- A function vanishing at all small fields (in the sup norm) has the derivatives `0` at `0`. -/
theorem dirDeriv_eq_zero_of_small {G : Field ℤ (Lie N) → ℝ} {η : ℝ} (hη : 0 < η)
    (hG : ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ < η) → G B = 0) {n : ℕ} (fs : Fin n → Link ℤ)
    (Ys : Fin n → Lie N) : dirDeriv G 0 fs Ys = 0 := by
  set S := ∑ i, ‖Ys i‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hev : (fun τ : Fin n → ℝ => G (0 + ∑ i, τ i • atLink (fs i) (Ys i))) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) (div_pos hη (by linarith : (0 : ℝ) < 1 + S))]
      with τ hτ
    rw [mem_ball_zero_iff] at hτ
    refine hG _ fun f => ?_
    rw [zero_add]
    refine (norm_sum_atLink_le fs Ys τ f).trans_lt ?_
    rw [lt_div_iff₀ (by linarith)] at hτ
    nlinarith [norm_nonneg τ]
  unfold dirDeriv
  rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

/-- The jets of `log U_*` vanish on the tree. -/
theorem jetI_tree {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Lg : Linf N → Linf N} (hC : CutHyp K W0 r r' Ustar Lg)
    (B : Field ℤ (Lie N)) (k : ℕ) (l : Link ℤ) (hl : inTree K.b l) : jetI Ustar B k l = 0 := by
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  obtain ⟨η, hη, hηA⟩ := YMFlow.Lib.SUChart.exists_absSU_expSU_lt hN hC.r'_pos
  have h0 : ∀ α, M2.taylorInsert (Gα Ustar l α) B k = 0 := fun α => by
    unfold M2.taylorInsert
    have : ∀ fs : Fin k → Link ℤ, dirDeriv (Gα Ustar l α) 0 fs (fun i => B (fs i)) = 0 := fun fs =>
      dirDeriv_eq_zero_of_small hη (fun B' hB' => by
        have hV : ∀ f, absSU (expMul B' 1 f) ≤ r' := fun f => by
          simp only [expMul, Pi.one_apply, mul_one]
          exact (hηA _ (hB' f)).le
        simp only [Gα, M2.coarseChart]
        rw [(hC.crit _ hV).1.1 l hl, YMFlow.Lib.SUChart.logSU_one, inner_zero_right]) fs _
    simp [this]
  simp [jetI, h0]

/-- The second derivative at the flat field decays (x.critcoeff `BoundZ` of order `0` at `V₀ = 1`). -/
theorem hess_flat_decay {K : Construction N ε} {W0 : LocalAction N c Cj}
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {c₁ C₁ : ℝ} (h1 : Ustar 1 = 1)
    (hB : ∀ p p' : FreeLinkZ K.b N, M2.CoeffBound (M2.coarseChart (fun V => critHessZ K W0 V (Ustar V) p p') 1) 0
      ![M2.cellZ K.b p.1.1.1, M2.cellZ K.b p'.1.1.1] 0 c₁ C₁) (hc₁ : 0 < c₁) (p p' : FreeLinkZ K.b N) :
    |critHessZ K W0 1 1 p p'| ≤ C₁ * Real.exp (-(c₁ * pdist (M2.cellZ K.b p.1.1.1) (M2.cellZ K.b p'.1.1.1))) := by
  have h := (hB p p').2 Fin.elim0 Fin.elim0
  have he : expMul (0 : Field ℤ (Lie N)) 1 = (1 : Field ℤ (SU N)) := by
    funext f; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
  have hd : dirDeriv (M2.coarseChart (fun V => critHessZ K W0 V (Ustar V) p p') 1) 0
      (Fin.elim0 : Fin 0 → Link ℤ) Fin.elim0 = critHessZ K W0 1 1 p p' := by
    simp only [dirDeriv, iteratedFDeriv_zero_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      M2.coarseChart]
    rw [he, h1]
  rw [hd, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
  have hC₁ : 0 ≤ C₁ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) (Real.exp_pos _)
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC₁)
  refine mul_le_mul_of_nonneg_left ?_ hc₁.le
  have hle : pdist (M2.cellZ K.b p.1.1.1) (M2.cellZ K.b p'.1.1.1) ≤
      M2.ptDiam (Fin.append ![M2.cellZ K.b p.1.1.1, M2.cellZ K.b p'.1.1.1]
        fun i : Fin 0 => ((Fin.elim0 i : Link ℤ)).1) :=
    Finset.le_sup (f := fun st : Fin (2 + 0) × Fin (2 + 0) => pdist
      (Fin.append ![M2.cellZ K.b p.1.1.1, M2.cellZ K.b p'.1.1.1] (fun i : Fin 0 => ((Fin.elim0 i : Link ℤ)).1) st.1)
      (Fin.append ![M2.cellZ K.b p.1.1.1, M2.cellZ K.b p'.1.1.1] (fun i : Fin 0 => ((Fin.elim0 i : Link ℤ)).1) st.2))
      (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))
  exact_mod_cast hle

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem dependsOn_const_mul {g : Field ℤ (SU N) → ℝ} {Z : Set (Link ℤ)} (hg : DependsOn g Z) (β : ℝ) :
    DependsOn (fun U => β * g U) Z := by
  intro U U' h
  simp only [hg U U' h]

theorem atZ_mem (Z : Finset (Link ℤ)) (e : Link ℤ) (he : e ∈ Z) (X : Lie N) :
    atZ Z e X = Pi.single (⟨e, he⟩ : Z) X := by
  funext l
  simp only [atZ, atLink, Pi.single_apply, Subtype.ext_iff]

theorem atZ_notMem (Z : Finset (Link ℤ)) (e : Link ℤ) (he : e ∉ Z) (X : Lie N) :
    atZ Z e X = 0 := by
  funext l
  have : l.1 ≠ e := fun h => he (h ▸ l.2)
  simp [atZ, atLink, this]

/-- `D²(chart g)(0)[X δ_e, Y δ_{e'}]` is the derivative form of `g`. -/
theorem hess_chart_eq_derivForm (g : Field ℤ (SU N) → ℝ) (Z : Finset (Link ℤ)) (e e' : Link ℤ)
    (X Y : Lie N) :
    iteratedFDeriv ℝ 2 (chart g Z 1) 0 ![atZ Z e X, atZ Z e' Y] = derivForm g Z 2 ![e, e'] ![X, Y] := by
  rw [YMFlow.Lib.Taylor.derivForm_apply]
  split_ifs with h
  · unfold derivX
    congr 1
    funext i; fin_cases i
    · exact atZ_mem Z e (h 0) X
    · exact atZ_mem Z e' (h 1) Y
  · push Not at h
    obtain ⟨i, hi⟩ := h
    fin_cases i
    · rw [atZ_notMem Z e hi]
      exact (iteratedFDeriv ℝ 2 (chart g Z 1) 0).map_coord_zero (0 : Fin 2) rfl
    · rw [atZ_notMem Z e' hi]
      exact (iteratedFDeriv ℝ 2 (chart g Z 1) 0).map_coord_zero (1 : Fin 2) rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem abs_one_le (K : Construction N ε) {r' : ℝ} (hr' : 0 < r') : ∀ f : Link ℤ, absSU ((1 : Field ℤ (SU N)) f) ≤ r' :=
  fun _ => by rw [Pi.one_apply, YMFlow.Lib.SUChart.absSU_one' (lt_of_lt_of_le (by norm_num) K.two_le_N)]; exact hr'.le

theorem abs_one_lt (K : Construction N ε) {r' : ℝ} (hr' : 0 < r') : ∀ f : Link ℤ, absSU ((1 : Field ℤ (SU N)) f) < r' :=
  fun _ => by rw [Pi.one_apply, YMFlow.Lib.SUChart.absSU_one' (lt_of_lt_of_le (by norm_num) K.two_le_N)]; exact hr'

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ}

/-- The derivatives along the slices at `0` only see the function at small fields. -/
theorem dirDeriv_congr_small {G₁ G₂ : Field ℤ (Lie N) → ℝ} {η : ℝ} (hη : 0 < η)
    (hG : ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ < η) → G₁ B = G₂ B) {n : ℕ} (fs : Fin n → Link ℤ)
    (Ys : Fin n → Lie N) : dirDeriv G₁ 0 fs Ys = dirDeriv G₂ 0 fs Ys := by
  set S := ∑ i, ‖Ys i‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hev : (fun τ : Fin n → ℝ => G₁ (0 + ∑ i, τ i • atLink (fs i) (Ys i))) =ᶠ[𝓝 0]
      fun τ => G₂ (0 + ∑ i, τ i • atLink (fs i) (Ys i)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) (div_pos hη (by linarith : (0 : ℝ) < 1 + S))]
      with τ hτ
    rw [mem_ball_zero_iff] at hτ
    refine hG _ fun f => ?_
    rw [zero_add]
    refine (norm_sum_atLink_le fs Ys τ f).trans_lt ?_
    rw [lt_div_iff₀ (by linarith)] at hτ
    nlinarith [norm_nonneg τ]
  unfold dirDeriv
  rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]

theorem taylorInsert_congr_small {G₁ G₂ : Field ℤ (Lie N) → ℝ} {η : ℝ} (hη : 0 < η)
    (hG : ∀ B : Field ℤ (Lie N), (∀ f, ‖B f‖ < η) → G₁ B = G₂ B) (A : Field ℤ (Lie N)) (n : ℕ) :
    M2.taylorInsert G₁ A n = M2.taylorInsert G₂ A n := by
  unfold M2.taylorInsert
  congr 1
  exact tsum_congr fun fs => dirDeriv_congr_small hη hG fs _

/-- The coordinate `B ↦ ⟨u_α, B_f⟩` of a coarse field. -/
def cf (f : Link ℤ) (α : LieIdx N) (B : Field ℤ (Lie N)) : ℝ := inner ℝ (lieBasis N α) (B f)

/-- The coefficient of `τ_i` of a slice of `cf`. -/
def cfc {n : ℕ} (f : Link ℤ) (α : LieIdx N) (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) (i : Fin n) : ℝ :=
  inner ℝ (lieBasis N α) (atLink (fs i) (Ys i) f)

/-- The slices of `cf` are linear. -/
def cfL {n : ℕ} (f : Link ℤ) (α : LieIdx N) (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, cfc f α fs Ys i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

theorem cf_slice {n : ℕ} (f : Link ℤ) (α : LieIdx N) (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) :
    (fun τ : Fin n → ℝ => cf f α (0 + ∑ i, τ i • atLink (fs i) (Ys i))) = cfL f α fs Ys := by
  funext τ
  simp [cf, cfL, cfc, inner_sum, inner_smul_right, mul_comm]

theorem dirDeriv_cf_zero (f : Link ℤ) (α : LieIdx N) (fs : Fin 0 → Link ℤ) (Ys : Fin 0 → Lie N) :
    dirDeriv (cf f α) 0 fs Ys = 0 := by
  simp [dirDeriv, cf]

theorem dirDeriv_cf_one (f : Link ℤ) (α : LieIdx N) (fs : Fin 1 → Link ℤ) (Ys : Fin 1 → Lie N) :
    dirDeriv (cf f α) 0 fs Ys = cfc f α fs Ys 0 := by
  unfold dirDeriv
  rw [cf_slice, iteratedFDeriv_one_apply, ContinuousLinearMap.fderiv]
  simp [cfL]

theorem dirDeriv_cf_two (f : Link ℤ) (α : LieIdx N) {m : ℕ} (fs : Fin (m + 2) → Link ℤ)
    (Ys : Fin (m + 2) → Lie N) : dirDeriv (cf f α) 0 fs Ys = 0 := by
  unfold dirDeriv
  have h : (fun y => fderiv ℝ (cfL f α fs Ys) y) = fun _ => cfL f α fs Ys := by
    funext x; exact ContinuousLinearMap.fderiv _
  rw [cf_slice, iteratedFDeriv_succ_apply_right, h, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
  rfl

theorem abs_cfc_le {n : ℕ} (f : Link ℤ) (α : LieIdx N) (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) (i : Fin n) :
    |cfc f α fs Ys i| ≤ if fs i = f then ‖Ys i‖ else 0 := by
  unfold cfc
  simp only [atLink, Pi.single_apply]
  by_cases h : f = fs i
  · rw [if_pos h, if_pos h.symm]
    refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [(lieBasis N).orthonormal.1 α, one_mul]
  · rw [if_neg h, if_neg (Ne.symm h), inner_zero_right, abs_zero]

theorem ptDiam_const {m : ℕ} (x : Pt ℤ) (xs : Fin m → Pt ℤ) (h : ∀ i, xs i = x) : M2.ptDiam xs = 0 := by
  unfold M2.ptDiam
  refine le_antisymm (Finset.sup_le fun st _ => ?_) (Nat.zero_le _)
  rw [h, h]
  unfold pdist
  simp [CoordAbs.cabs]

/-- The coefficients of `cf f α` decay from `f`. -/
theorem decay_cf (f : Link ℤ) (α : LieIdx N) : M2.HasDecayCoeffs (cf f α) f.1 := by
  intro n
  refine ⟨1, 1, one_pos, fun k es Xs => ?_, fun fs Ys => ?_⟩
  · rw [cf_slice]; exact (cfL f α es Xs).contDiff.contDiffAt
  · have hR : 0 ≤ 1 * Real.exp (-(1 * (M2.ptDiam (Fin.append ![f.1] fun i => (fs i).1) : ℝ))) *
        ∏ i, ‖Ys i‖ := by positivity
    match n, fs, Ys with
    | 0, fs, Ys => rw [dirDeriv_cf_zero, abs_zero]; exact hR
    | m + 2, fs, Ys => rw [dirDeriv_cf_two, abs_zero]; exact hR
    | 1, fs, Ys =>
      rw [dirDeriv_cf_one]
      refine (abs_cfc_le f α fs Ys 0).trans ?_
      split_ifs with h
      · have hd : M2.ptDiam (Fin.append ![f.1] fun i => (fs i).1) = 0 := by
          refine ptDiam_const f.1 _ fun i => ?_
          fin_cases i
          · rfl
          · show Fin.append ![f.1] (fun i => (fs i).1) (Fin.natAdd 1 0) = f.1
            rw [Fin.append_right, h]
        rw [hd, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, Fin.prod_univ_one]
        ring_nf; rfl
      · exact hR

/-- The insertion into `cf f α`. -/
theorem taylorInsert_cf (f : Link ℤ) (α : LieIdx N) (A : Field ℤ (Lie N)) (k : ℕ) :
    M2.taylorInsert (cf f α) A k = if k = 1 then inner ℝ (lieBasis N α) (A f) else 0 := by
  match k with
  | 0 => rw [taylorInsert_zero]; simp [cf]
  | m + 2 =>
    unfold M2.taylorInsert
    simp [dirDeriv_cf_two]
  | 1 =>
    unfold M2.taylorInsert
    simp only [dirDeriv_cf_one, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    rw [tsum_eq_single (fun _ => f)]
    · simp [cfc, atLink]
    · intro fs hfs
      have h0 : fs 0 ≠ f := fun h => hfs (funext fun i => by fin_cases i; exact h)
      simp only [cfc, atLink, Pi.single_apply]
      rw [if_neg (Ne.symm h0), inner_zero_right]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem sum_pow_ite (n : ℕ) (t c : ℝ) :
    ∑ k ∈ Finset.range (n + 1), t ^ k * (if k = 1 then c else 0) = (if 1 ≤ n then t else 0) * c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.2 (by omega)) fun k _ hk => by simp [hk]]
    simp [show 1 ≤ n from hn]

theorem sum_basis_smul (x : LieIdx N → ℝ) (t : ℝ) (Z : Lie N) (h : ∀ α, x α = t * inner ℝ (lieBasis N α) Z) :
    ∑ α, x α • lieBasis N α = t • Z := by
  simp only [h, mul_smul, ← Finset.smul_sum, (lieBasis N).sum_repr' Z]

theorem expMul_one_apply (A : Field ℤ (Lie N)) (e : Link ℤ) : expMul A (1 : Field ℤ (SU N)) e = expSU (A e) := by
  simp [expMul]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ComplexOrder
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem cov_zero {ι κ : Type} [Fintype ι] [Fintype κ] {adE : Matrix ι ι ℝ} {adE' : Matrix κ κ ℝ}
    {O : TKernel ι κ} {Oz : Pt ℤ → Fin 3 → Matrix ι κ ℝ} (h : O.IsCovariantWith adE adE' Oz) (y z : Pt ℤ) :
    O 0 y (y + z) = Oz z 0 := by
  rw [h.2.2 y z 0, covCoeff_eq, rexp_0]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The second derivative of a coarse term in the two directions `β, β'`, as a function of `(t, v)`. -/
def Ψρ2 (K : Construction N ε) (i : Dir) (A : Lie N) (β β' : YMFlow.Lib.Taylor.XB K → Lie N) (x : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N)) : ℝ :=
  iteratedFDeriv ℝ 2 (Rρ K i A) (x.1, (0, x.2)) ![(0, (β, 0)), (0, (β', 0))]

/-- The embedding `(t, v) ↦ (t, 0, v)`. -/
def jρ2 (K : Construction N ε) : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N) →L[ℝ] ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) :=
  (ContinuousLinearMap.fst ℝ ℝ (YMFlow.Lib.Taylor.XB K → Lie N)).prod
    ((ContinuousLinearMap.inr ℝ (YMFlow.Lib.Taylor.XB K → Lie N) (YMFlow.Lib.Taylor.XB K → Lie N)).comp (ContinuousLinearMap.snd ℝ ℝ (YMFlow.Lib.Taylor.XB K → Lie N)))

theorem jρ2_apply (K : Construction N ε) (x : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N)) : jρ2 K x = (x.1, (0, x.2)) := rfl

theorem contDiffAt_Ψρ2 (K : Construction N ε) (i : Dir) (A : Lie N) (β β' : YMFlow.Lib.Taylor.XB K → Lie N) (k : ℕ) :
    ContDiffAt ℝ k (Ψρ2 K i A β β') 0 := by
  have h1 : ContDiffAt ℝ k (iteratedFDeriv ℝ 2 (Rρ K i A)) (jρ2 K 0) := by
    rw [map_zero]
    exact (contDiffAt_Rρ K i A (k + 2)).iteratedFDeriv_right (by push_cast; exact le_rfl)
  have h2 := h1.comp (0 : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N)) (jρ2 K).contDiff.contDiffAt
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) ℝ
    ![(0, (β, 0)), (0, (β', 0))]).contDiff.contDiffAt.comp (0 : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N)) h2

/-- The second derivative of `y ↦ g(t, y)`. -/
theorem iteratedFDeriv_slice_CriticalField {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ × E → ℝ} {t : ℝ}
    {y : E} (hg : ContDiffAt ℝ 2 g (t, y)) (m : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun y' => g (t, y')) y m = iteratedFDeriv ℝ 2 g (t, y) fun i => (0, m i) := by
  have e1 : (fun y' => g (t, y')) = (fun z => g ((t, 0) + z)) ∘ ContinuousLinearMap.inr ℝ ℝ E := by
    funext y'; simp
  have hc : ContDiffAt ℝ 2 (fun z => g ((t, (0 : E)) + z)) (ContinuousLinearMap.inr ℝ ℝ E y) := by
    have h0 : ((t, (0 : E)) + ContinuousLinearMap.inr ℝ ℝ E y) = (t, y) := by simp
    have hg' : ContDiffAt ℝ 2 g ((t, (0 : E)) + ContinuousLinearMap.inr ℝ ℝ E y) := by rw [h0]; exact hg
    exact hg'.comp _ ((contDiffAt_const (c := ((t, (0 : E)) : ℝ × E))).add contDiffAt_id)
  rw [e1, iteratedFDeriv_comp_right_at _ hc le_rfl, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left]
  have h0 : ((t, (0 : E)) + ContinuousLinearMap.inr ℝ ℝ E y) = (t, y) := by simp
  rw [h0]
  rfl

/-- The coarse term at `V_f = exp(tA)`, `U = exp(a)` is a value of `Ψρ2`. -/
theorem hterm_rho_eq (K : Construction N ε) (i : Dir) (A : Lie N) (t : ℝ) (p : Pt ℤ) (a : Field ℤ (Lie N))
    (e e' : Link ℤ) (Y Y' : Lie N) (hD : ContDiffAt ℝ 2 (Rρ K i A) (t, (0, rB (YMFlow.Lib.Taylor.XB K) p a))) :
    hterm (gρ K (expSU (t • A)) i) p (expMul a 1) e e' Y Y' =
      Ψρ2 K i A (rv (YMFlow.Lib.Taylor.XB K) p e Y) (rv (YMFlow.Lib.Taylor.XB K) p e' Y') (t, rB (YMFlow.Lib.Taylor.XB K) p a) := by
  have e1 : Gc (gρ K (expSU (t • A)) i) (YMFlow.Lib.Taylor.XB K) (translate p 1) = fun y => Rρ K i A (t, y) := rfl
  have hG : ContDiffAt ℝ 2 (Gc (gρ K (expSU (t • A)) i) (YMFlow.Lib.Taylor.XB K) (translate p 1)) (0, rB (YMFlow.Lib.Taylor.XB K) p a) := by
    rw [e1]
    exact hD.comp _ ((contDiffAt_const (c := t)).prodMk contDiffAt_id)
  rw [hterm_eq_phiT _ _ (dep_gρ K _ i) p a 1 e e' Y Y' hG]
  unfold phiT Ψρ2
  rw [e1, YMFlow.Lib.Taylor.iteratedFDeriv_slice_CriticalField hD]
  congr 1
  funext j
  fin_cases j <;> rfl

end YMFlow.Lib.Taylor
