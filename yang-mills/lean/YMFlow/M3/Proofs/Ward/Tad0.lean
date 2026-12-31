module

public import YMFlow.M3.Proofs.Ward.OneS
public import YMFlow.M3.Proofs.Ward.TInv

/-!
# l.ward, helper: the tadpole vanishes on one lattice

The inversion maps the link `e` to its translate by `u = -2x_e - e_i`. So the tadpole `p` satisfies `-p = E_u p` at `e`, where `E_u`
is a power series in `t` with the value `1` at `t = 0`. Order by order this gives `p = 0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Ward

open YMFlow

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

theorem zero_of_series {I : Type} [Fintype I] [DecidableEq I] {E : I → I → Lib.Ward.T3} (h0 : ∀ a b, E a b 0 = if a = b then 1 else 0)
    {p : I → Lib.Ward.T3} (h : ∀ r, ∑ a, E r a * -(p a) = p r) : p = 0 := by
  have hc : ∀ r n, ∑ a, (E r a * -(p a)) n = p r n := fun r n => by rw [← Lib.Ward.T3.finset_sum_apply, h]
  have p0 : ∀ r, p r 0 = 0 := fun r => by
    have := hc r 0
    have e : ∀ a, (E r a * -(p a)) 0 = if r = a then -(p a 0) else 0 := fun a => by
      show E r a 0 * -(p a 0) = _
      rw [h0]; split_ifs <;> simp
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    linarith
  have p1 : ∀ r, p r 1 = 0 := fun r => by
    have := hc r 1
    have e : ∀ a, (E r a * -(p a)) 1 = if r = a then -(p a 1) else 0 := fun a => by
      show E r a 0 * -(p a 1) + E r a 1 * -(p a 0) = _
      rw [h0, p0]; split_ifs <;> simp
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    linarith
  have p2 : ∀ r, p r 2 = 0 := fun r => by
    have := hc r 2
    have e : ∀ a, (E r a * -(p a)) 2 = if r = a then -(p a 2) else 0 := fun a => by
      show E r a 0 * -(p a 2) + E r a 1 * -(p a 1) + E r a 2 * -(p a 0) = _
      rw [h0, p0, p1]; split_ifs <;> simp
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    linarith
  funext r
  refine Lib.Ward.T3.ext fun n => ?_
  fin_cases n
  exacts [p0 r, p1 r, p2 r]

theorem linkInv_eq_shL (e : Link ℤ) : Lib.Torus.flipLink e = Lib.Misc.tl (-(2 : ℤ) • e.1 - unit e.2) e := by
  refine Prod.ext ?_ rfl
  funext k
  simp only [Lib.Torus.flipLink, Lib.Misc.tl, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The tadpole of every pair vanishes on one lattice.** -/
theorem tadpole_zero (W0 : LocalAction N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N)
    (h0 : Lib.Ward.StatEv W0.toLocalTerms X) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (h1 : ∀ t, |t| ≤ t₀ → ∀ (e : Link ℤ) (Y : Lie N),
      HasDerivAt (fun s : ℝ => W1.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0)
    {G : TKer N (Link ℤ) (Link ℤ)} {Nk : TKer N (Pt ℤ) (Link ℤ)} (hp : IsPair W0.toLocalTerms X G Nk) (i : FLab N) (n : Fin 3) :
    tadpole W0.toLocalTerms W1 H X G Nk i n = 0 := by
  have s := Lib.Ward.spOk_one W0.toLocalTerms W1 H X h0 (Lib.Ward.statEv_of ht₀ h1)
  have hP := s.isP hp
  set p : FLab N → Lib.Ward.T3 := (Lib.Ward.VD.ofS (oneLattice W0.toLocalTerms W1 H X) (Lib.Ward.wS linkSites) (Lib.Ward.wS ptSites)
    (fun φ => Lib.Misc.sL φ.1 ×ˢ Finset.univ) Lib.Ward.cCC).P (Lib.Ward.tl G.lab) (Lib.Ward.tl Nk.lab) with hpd
  have hm : ∀ (i : FLab N) (n : Fin 3), tadpole W0.toLocalTerms W1 H X G Nk i n = p i n := fun i n =>
    Lib.Ward.tadpole_eq s.ok hP.G_gg hP.N_gg i n
  have hi : ∀ i, p (invF i) = -(p i) := fun i => Lib.Ward.T3.ext fun n => by
    rw [← hm, tadpole_invF W0 W1 H X G Nk hp.2.2.2.1 hp.2.2.2.2.2.2.2.1 (Lib.Ward.calWVert_one W1 H X ht₀ h1), hm]
    rfl
  set u := -(2 : ℤ) • i.1.1 - unit i.1.2
  have hv := fun r => (s.cov u).P_inv s.ok hP (s.covP hp u) (i.1, r)
  have key : (fun r => p (i.1, r)) = 0 := by
    refine zero_of_series (E := fun r a => Lib.Ward.eM X u (midpt i.1) r a) (fun a b => Lib.Ward.eM_zero X u _ a b) fun r => ?_
    refine Eq.trans ?_ (hv r)
    rw [Lib.Ward.act_Um]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : linkSites.shift u i.1 = (invF (i.1, a)).1 := (linkInv_eq_shL i.1).symm
    rw [← hi (i.1, a)]
    show Lib.Ward.eM X u (midpt i.1) r a * _ = Lib.Ward.eM X u (midpt i.1) r a * p (linkSites.shift u i.1, a)
    rw [e]
    rfl
  rw [hm]
  exact congrFun (congrFun key i.2) n

end YMFlow.M3.Proofs.Ward
