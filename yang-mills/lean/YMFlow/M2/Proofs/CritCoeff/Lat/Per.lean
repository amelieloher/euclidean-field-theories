module

public import YMFlow.M2.Proofs.CritCoeff.Lat.Cov
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Taylor.Taylor10

/-!
# The critical field and the second derivative of a periodic coarse field

The gradient commutes with the pull back from `LT` to a covering lattice `LZ` (`grad_per`). Hence the critical field of the
pull back is the pull back of the critical field (`sol_per`), the second derivatives along them are intertwined
(`opR_per`), and so are the resolvents (`res_per`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc R' Rc' : Type} [CommRing R] [CommRing Rc] [CommRing R'] [CommRing Rc']
  {c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W : LocalTerms N c Cj} {h : Lib.Critical.SUFacts N c₁} {D : Lib.Critical.JetC K h}
  {LZ : Lib.Critical.Lat R Rc} {LT : Lib.Critical.Lat R' Rc'}

namespace CovL

variable (V : CovL LZ LT)

/-- The projection of the free links. -/
def pF (e : LZ.Fr) : LT.Fr := ⟨V.pf e.1, fun ht => e.2 ((V.tree e.1).2 ht)⟩

/-- The projection of the free coordinates. -/
def pL (p : LZ.FL N) : LT.FL N := ⟨(V.pf p.1.1, p.1.2), fun ht => p.2 ((V.tree p.1.1).2 ht)⟩

variable (N) in
/-- The pull back of the triples. -/
def perZ : LT.ZP N →L[ℝ] LZ.ZP N :=
  (pull ℝ V.pF).prodMap ((pull ℝ V.pF).prodMap (pull ℝ V.pc))

theorem perZ_apply (z : LT.ZP N) : V.perZ N z = (pull ℝ V.pF z.1, (pull ℝ V.pF z.2.1, pull ℝ V.pc z.2.2)) := rfl

theorem norm_perZ_le (z : LT.ZP N) : ‖V.perZ N z‖ ≤ ‖z‖ := by
  rw [perZ_apply, Prod.norm_mk, Prod.norm_mk]
  exact max_le ((norm_pull_le ℝ _ _).trans (norm_fst_le z)) (max_le
    ((norm_pull_le ℝ _ _).trans ((norm_fst_le z.2).trans (norm_snd_le z)))
    ((norm_pull_le ℝ _ _).trans ((norm_snd_le z.2).trans (norm_snd_le z))))

theorem perZ_mem {z : LT.ZP N} {ρ : ℝ} (hz : z ∈ Metric.ball 0 ρ) : V.perZ N z ∈ Metric.ball 0 ρ :=
  mem_ball_zero_iff.2 ((V.norm_perZ_le z).trans_lt (mem_ball_zero_iff.1 hz))

theorem extF_per (a : Lib.Critical.FE LT.Fr (Lie N)) (g : Link R) : LZ.extF (⇑(pull ℝ V.pF a)) g = LT.extF (⇑a) (V.pf g) := by
  by_cases hg : LZ.tree g
  · rw [LZ.extF_tree _ hg, LT.extF_tree _ ((V.tree g).1 hg)]
  · rw [LZ.extF_free _ ⟨g, hg⟩]; exact (LT.extF_free _ (V.pF ⟨g, hg⟩)).symm

theorem rdF_per {S : Finset (Link ℤ)} {rd : Link ℤ → Link R} {rd' : Link ℤ → Link R'} (hrd : ∀ e, V.pf (rd e) = rd' e)
    (a : Lib.Critical.FE LT.Fr (Lie N)) : (LZ.rdF rd (pull ℝ V.pF a) : S → Lie N) = LT.rdF rd' a := by
  funext e
  rw [LZ.rdF_apply, LT.rdF_apply, V.extF_per, hrd]

theorem prS_per (S : Finset (Link ℤ)) {rd : Link ℤ → Link R} {rd' : Link ℤ → Link R'} (hrd : ∀ e, V.pf (rd e) = rd' e)
    (z : LT.ZP N) : LZ.prS S rd (V.perZ N z) = LT.prS S rd' z := by
  rw [LZ.prS_apply, LT.prS_apply, perZ_apply]
  exact Prod.ext (V.rdF_per hrd _) (V.rdF_per hrd _)

/-- **The gradient commutes with the pull back.** -/
theorem gradAt_per [DecidableEq R] [DecidableEq R'] {z : LT.ZP N} (hz : z ∈ Metric.ball 0 D.ρ) (e : LZ.Fr) :
    (Lib.Critical.latFam K W D.KJ D.CQ LZ).gradAt e (V.perZ N z) = (Lib.Critical.latFam K W D.KJ D.CQ LT).gradAt (V.pF e) z := by
  refine ext_inner_right ℝ fun X => ?_
  obtain ⟨s1, e1⟩ := inner_gradAt (K := K) (W := W) (V.perZ_mem hz) e X
  obtain ⟨s2, e2⟩ := inner_gradAt (K := K) (W := W) hz (V.pF e) X
  have a1 := s1.comp_injective Sum.inl_injective
  have a2 := s1.comp_injective Sum.inr_injective
  have b1 := s2.comp_injective Sum.inl_injective
  have b2 := s2.comp_injective Sum.inr_injective
  rw [e1, e2]
  refine (a1.tsum_sum a2).trans (Eq.trans (congrArg₂ (· + ·) ?_ ?_) (b1.tsum_sum b2).symm)
  · have c1 := fun p : Pt R × Finset (Link ℤ) => fd_inl (K := K) (W := W) p (V.perZ_mem hz) e X
    have c2 := fun p : Pt R' × Finset (Link ℤ) => fd_inl (K := K) (W := W) p hz (V.pF e) X
    refine (tsum_congr c1).trans (Eq.trans ?_ (tsum_congr c2).symm)
    refine match_sum (σ := fun S : Finset (Link ℤ) => S) (p := fun S s x => LZ.rdW x s.1 = e.1)
      (p' := fun S s x => LT.rdW x s.1 = (V.pF e).1)
      (g := fun S s x => fderiv ℝ (Lib.Critical.FW (W.a S) S) (LZ.prS S (LZ.rdW x) (V.perZ N z)) (Pi.single s X, 0))
      (g' := fun S s x => fderiv ℝ (Lib.Critical.FW (W.a S) S) (LT.prS S (LT.rdW x) z) (Pi.single s X, 0))
      (fun S s x x' h1 h2 => LZ.injW s.1 x x' (h1.trans h2.symm)) (fun S s x x' h1 h2 => LT.injW s.1 x x' (h1.trans h2.symm))
      (fun S s => V.exW s.1 e.1) (fun S s x x' h1 h2 => ?_) (a1.congr fun p => c1 p) (b1.congr fun p => c2 p)
    have h3 := V.eqW s.1 x x' ((congrArg V.pf h1).trans h2.symm)
    rw [V.prS_per S h3]
  · have c1 := fun f : Link Rc => fd_inr (K := K) (W := W) f (V.perZ_mem hz) e X
    have c2 := fun f : Link Rc' => fd_inr (K := K) (W := W) f hz (V.pF e) X
    refine (tsum_congr c1).trans (Eq.trans ?_ (tsum_congr c2).symm)
    refine match_sum (P := Pt Rc) (P' := Pt Rc') (Q := Dir) (σ := fun _ => Lib.Taylor.XB K)
      (p := fun i s x => LZ.rdQ (x, i) s.1 = e.1) (p' := fun i s x => LT.rdQ (x, i) s.1 = (V.pF e).1)
      (g := fun i s x => fderiv ℝ (Lib.Critical.FQ K i) (LZ.prQ (Lib.Taylor.XB K) (x, i) (V.perZ N z)) ((Pi.single s X, 0), 0))
      (g' := fun i s x => fderiv ℝ (Lib.Critical.FQ K i) (LT.prQ (Lib.Taylor.XB K) (x, i) z) ((Pi.single s X, 0), 0))
      (fun i s x x' h1 h2 => congrArg Prod.fst (LZ.injQ s.1 (x, i) (x', i) rfl (h1.trans h2.symm)))
      (fun i s x x' h1 h2 => congrArg Prod.fst (LT.injQ s.1 (x, i) (x', i) rfl (h1.trans h2.symm)))
      (fun i s => V.exQ i s.1 e.1) (fun i s x x' h1 h2 => ?_) (a2.congr fun p => c1 p) (b2.congr fun p => c2 p)
    obtain ⟨h3, h4⟩ := V.eqQ i s.1 x x' ((congrArg V.pf h1).trans h2.symm)
    have h5 : LZ.prQ (Lib.Taylor.XB K) (x, i) (V.perZ N z) = LT.prQ (Lib.Taylor.XB K) (x', i) z := by
      rw [LZ.prQ_apply, LT.prQ_apply, V.prS_per _ h4]
      refine Prod.ext rfl ?_
      change z.2.2 (V.pc (x, i)) = z.2.2 (x', i)
      rw [h3]
    rw [h5]

theorem grad_per [DecidableEq R] [DecidableEq R'] {z : LT.ZP N} (hz : z ∈ Metric.ball 0 D.ρ) :
    (Lib.Critical.latFam K W D.KJ D.CQ LZ).grad (V.perZ N z) = pull ℝ V.pF ((Lib.Critical.latFam K W D.KJ D.CQ LT).grad z) := by
  ext1; funext e
  rw [(Lib.Critical.latFam_good K W D LZ).grad_apply (V.perZ_mem hz), V.gradAt_per hz, pull_apply,
    (Lib.Critical.latFam_good K W D LT).grad_apply hz]

/-- The second derivative commutes with the pull back. -/
theorem dx_per [DecidableEq R] [DecidableEq R'] {z : LT.ZP N} (hz : z ∈ Metric.ball 0 D.ρ) (y : Lib.Critical.FE LT.Fr (Lie N)) :
    Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ LZ).grad (V.perZ N z) (pull ℝ V.pF y) =
      pull ℝ V.pF (Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ LT).grad z y) := by
  have ho : IsOpen (Metric.ball (0 : LT.ZP N) D.ρ) := Metric.isOpen_ball
  have h1 := (((Pack.bd_grad (K := K) (W := W) (D := D) LZ).contDiffAt Metric.isOpen_ball (V.perZ_mem hz) 1).differentiableAt
    (by simp)).hasFDerivAt.comp z (V.perZ N).hasFDerivAt
  have h2 := (pull ℝ V.pF : Lib.Critical.FE LT.Fr (Lie N) →L[ℝ] Lib.Critical.FE LZ.Fr (Lie N)).hasFDerivAt.comp z
    (((Pack.bd_grad (K := K) (W := W) (D := D) LT).contDiffAt ho hz 1).differentiableAt (by simp)).hasFDerivAt
  have h0 : (⇑(pull ℝ V.pF : Lib.Critical.FE LT.Fr (Lie N) →L[ℝ] Lib.Critical.FE LZ.Fr (Lie N)) ∘ (Lib.Critical.latFam K W D.KJ D.CQ LT).grad) =ᶠ[𝓝 z]
      (Lib.Critical.latFam K W D.KJ D.CQ LZ).grad ∘ ⇑(V.perZ N) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact (V.grad_per (K := K) (W := W) hw).symm
  have h3 := h1.congr_of_eventuallyEq h0
  have h4 := DFunLike.congr_fun (h3.unique h2) (y, 0)
  have h5 : V.perZ N (y, 0) = (pull ℝ V.pF y, 0) := by
    rw [perZ_apply]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact map_zero _
    · exact map_zero _
  change fderiv ℝ (Lib.Critical.latFam K W D.KJ D.CQ LZ).grad (V.perZ N z) (V.perZ N (y, 0)) = _ at h4
  rw [h5] at h4
  exact h4

end CovL

end YMFlow.M2.Proofs.CritCoeff
