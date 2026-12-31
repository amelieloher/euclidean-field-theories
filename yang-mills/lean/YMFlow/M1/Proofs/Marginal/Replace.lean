module

public import YMFlow.M1.Proofs.Marginal.Geom
public import YMFlow.M1.Proofs.Marginal.Cond
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc11

/-!
# Marginal: the replacement of the links above `Y` on a torus

If reduction modulo `L` is injective on the vertices of the plaquettes around `Y`, then
`q_k(u | U) = Q(u, per U)`, `Σ(u, replace u' U) = Σ(u, U)`, and Wilson's action of `replace u U`
is `Σ(u, U)` plus a term which does not depend on `u`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace YMFlow.M1.Marginal

open YMFlow YMFlow.Marginal YMFlow.InfVol

variable {N : ℕ}

theorem hol_periodic (L : ℕ+) (V : Field (Torus L) (SU N)) (p : Plaq ℤ) :
    hol (periodic L V) p = hol V (plaqProj L p) := by
  simp [hol, periodic, projLink, plaqProj, Lib.Misc.proj_add, Lib.Misc.proj_unit]

theorem replace_proj {L : ℕ+} {Y : Finset (Link ℤ)} (hinj : Set.InjOn (proj L) (plaqPoints Y))
    (u : ↥Y → SU N) (U : Field (Torus L) (SU N)) (f : ↥Y) :
    replace L Y u U (projLink L f.1) = u f := by
  have h : ∃ f' : ↥Y, projLink L f'.1 = projLink L f.1 := ⟨f, rfl⟩
  rw [replace, dif_pos h]
  congr 1
  exact Subtype.ext (projLink_injOn hinj (fst_mem_plaqPoints h.choose.2) (fst_mem_plaqPoints f.2)
    h.choose_spec)

theorem replace_of_not {L : ℕ+} {Y : Finset (Link ℤ)} (u : ↥Y → SU N)
    (U : Field (Torus L) (SU N)) (e : Link (Torus L)) (h : ∀ f : ↥Y, projLink L f.1 ≠ e) :
    replace L Y u U e = U e := by
  rw [replace, dif_neg (by rintro ⟨f, hf⟩; exact h f hf)]

theorem replace_replace (L : ℕ+) (Y : Finset (Link ℤ)) (u u' : ↥Y → SU N)
    (U : Field (Torus L) (SU N)) :
    replace L Y u (replace L Y u' U) = replace L Y u U := by
  funext e
  by_cases h : ∃ f : ↥Y, projLink L f.1 = e
  · rw [replace, dif_pos h, replace, dif_pos h]
  · rw [replace, dif_neg h, replace, dif_neg h, replace, dif_neg h]

theorem continuous_replace (L : ℕ+) (Y : Finset (Link ℤ)) :
    Continuous fun x : (↥Y → SU N) × Field (Torus L) (SU N) => replace L Y x.1 x.2 := by
  refine continuous_pi fun e => ?_
  by_cases h : ∃ f : ↥Y, projLink L f.1 = e
  · simp only [replace, dif_pos h]
    exact (continuous_apply _).comp continuous_fst
  · simp only [replace, dif_neg h]
    exact (continuous_apply _).comp continuous_snd

theorem restr_periodic_replace {L : ℕ+} {Y : Finset (Link ℤ)}
    (hinj : Set.InjOn (proj L) (plaqPoints Y)) (u : ↥Y → SU N) (U : Field (Torus L) (SU N)) :
    restr Y (periodic L (replace L Y u U)) = u := by
  funext f
  exact replace_proj hinj u U f

theorem sigma_replace (L : ℕ+) (Y : Finset (Link ℤ)) (u u' : ↥Y → SU N)
    (U : Field (Torus L) (SU N)) : sigma L Y u (replace L Y u' U) = sigma L Y u U := by
  simp only [sigma, replace_replace]

theorem periodic_replace_eq {L : ℕ+} {Y : Finset (Link ℤ)}
    (hinj : Set.InjOn (proj L) (plaqPoints Y)) (u : ↥Y → SU N) (U : Field (Torus L) (SU N))
    {p : Plaq ℤ} (hp : p ∈ plaqAround Y) (k : Fin 4) :
    periodic L (replace L Y u U) (p.links k) = extY Y u (periodic L U) (p.links k) := by
  have hmem := (links_mem_plaqPoints hp k).1
  by_cases h : p.links k ∈ Y
  · rw [extY, dif_pos h]
    exact replace_proj hinj u U ⟨_, h⟩
  · rw [extY, dif_neg h]
    refine replace_of_not u U _ fun f hf => h ?_
    have := projLink_injOn hinj (fst_mem_plaqPoints f.2) hmem hf
    rw [← this]; exact f.2

theorem sigma_eq {L : ℕ+} {Y : Finset (Link ℤ)} (hinj : Set.InjOn (proj L) (plaqPoints Y))
    (u : ↥Y → SU N) (U : Field (Torus L) (SU N)) :
    sigma L Y u U = sigmaT Y u (periodic L U) := by
  unfold sigma sigmaT
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Lib.Misc.hol_congr _ _ p (periodic_replace_eq hinj u U hp)]

theorem qk_eq {L : ℕ+} {Y : Finset (Link ℤ)} (hinj : Set.InjOn (proj L) (plaqPoints Y))
    (β : ℝ) (u : ↥Y → SU N) (U : Field (Torus L) (SU N)) :
    qk β L Y u U = Q N β Y u (periodic L U) := by
  unfold qk Q Zt wgt
  simp only [sigma_eq hinj]

/-- The part of Wilson's action carried by the plaquettes which are not below a plaquette around `Y`. -/
def restPart (L : ℕ+) (Y : Finset (Link ℤ)) (U : Field (Torus L) (SU N)) : ℝ :=
  open Classical in
  ∑ p ∈ Finset.univ \ (plaqAround Y).image (plaqProj L), rho (hol U p)

theorem continuous_restPart (L : ℕ+) (Y : Finset (Link ℤ)) :
    Continuous (restPart (N := N) L Y) := by
  unfold restPart
  exact continuous_finsetSum _ fun p _ => (continuous_rho N).comp (continuous_hol p)

theorem wilsonAction_replace {L : ℕ+} {Y : Finset (Link ℤ)}
    (hinj : Set.InjOn (proj L) (plaqPoints Y)) (u : ↥Y → SU N) (U : Field (Torus L) (SU N)) :
    wilsonAction (replace L Y u U) = sigma L Y u U + restPart L Y U := by
  classical
  have key : wilsonAction (replace L Y u U) =
      ∑ p ∈ Finset.univ \ (plaqAround Y).image (plaqProj L), rho (hol (replace L Y u U) p) +
      ∑ p ∈ (plaqAround Y).image (plaqProj L), rho (hol (replace L Y u U) p) :=
    (Finset.sum_sdiff (Finset.subset_univ _)).symm
  have himg : ∑ p ∈ (plaqAround Y).image (plaqProj L), rho (hol (replace L Y u U) p) =
      sigma L Y u U := by
    rw [Finset.sum_image fun p hp p' hp' h => plaqProj_injOn hinj hp hp' h]
    unfold sigma
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hol_periodic]
  have hrest : ∑ p ∈ Finset.univ \ (plaqAround Y).image (plaqProj L),
      rho (hol (replace L Y u U) p) = restPart L Y U := by
    unfold restPart
    refine Finset.sum_congr rfl fun p' hp' => ?_
    rw [Lib.Misc.hol_congr _ U p' fun k => replace_of_not u U _ fun f hf => ?_]
    obtain ⟨p, hp, hpp⟩ := exists_lift f.2 (hf.trans rfl : projLink L f.1 = p'.links k)
    exact (Finset.mem_sdiff.1 hp').2 (Finset.mem_image.2 ⟨p, hp, hpp⟩)
  rw [key, himg, hrest, add_comm]

end YMFlow.M1.Marginal
