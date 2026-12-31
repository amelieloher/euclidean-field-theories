module

public import SigmaModel.Proofs.Gap.SeamIncrement.Bounds
public import SigmaModel.Proofs.Gap.SeamIncrement.Square
public import SigmaModel.Proofs.Gap.SeamIncrement.Terminal
import SigmaModel.Proofs.Gap.SeamSpin.Proof
import SigmaModel.Proofs.Gap.Annulus.Vertex
import SigmaModel.Proofs.Gap.GoodRing.Mass

/-! # GapSeamIncrement, matched vertex-energy increments, P2:L5819–5825. -/

public section

namespace SigmaModel

open Compact Stiff Gap Cal MeasureTheory

namespace GapSeamIncrement

private theorem reference_side {s : Schedule} (hs : s.Valid) :
    let R := s.sideAt false (Fin.last s.J)
    let R' := s.sideAt true (Fin.last s.J)
    R ≤ R' ∧ R' = s.mesh*(R'/s.mesh) := by
  let K := s.mesh
  let R := side s.L s.R s.J
  let t := 4*(R+1)
  let w := (t+K-1)/K
  have hk : 0 < K := hs.2.2.2.1
  simp only [Fin.val_last, Schedule.sideAt, Bool.false_eq_true, ite_false, ite_true,
    referenceSide, Nat.sub_self, pow_zero, mul_one]
  change R ≤ K*w ∧ K*w = K*(K*w/K)
  have he := Nat.div_add_mod (t+K-1) K
  have hm := Nat.mod_lt (t+K-1) hk
  exact ⟨by dsimp [w] at *; omega, by rw [Nat.mul_div_cancel_left _ hk]⟩

private theorem bounded_depth {d d₀ : ℕ} {B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hd : d ≤ d₀)
    {x y : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x-y| ≤ (2*B*Real.exp (c*d₀))*Real.exp (-c*d) := by
  refine (abs_sub x y).trans ((add_le_add hx hy).trans ?_)
  rw [mul_assoc, ← Real.exp_add]
  have he := Real.one_le_exp (show 0 ≤ c * (d₀ : ℝ) + -c * (d : ℝ) from by
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
    exact mul_nonneg hc (sub_nonneg.mpr (by exact_mod_cast hd)))
  calc
    _ = (2*B)*1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

private theorem large_depth {C C' c c' : ℝ} {d N M : ℕ} (hC' : 0 ≤ C') (hc : c ≤ c')
    (hd : 3 ≤ d) (hN : N ≤ M) (hC : C' * M * Real.exp (3*c') ≤ C) :
    C' * N * Real.exp (-c' * ((d-3 : ℕ) : ℝ)) ≤ C * Real.exp (-c*d) := by
  have hd' : ((d-3 : ℕ) : ℝ) = (d : ℝ)-3 := Nat.cast_sub hd
  have he : -c' * ((d-3 : ℕ) : ℝ) = 3*c' + -c'*d := by rw [hd']; ring
  rw [he, Real.exp_add, ← mul_assoc]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le ?_
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hN) hC') (Real.exp_pos _).le).trans hC
  · exact mul_le_mul_of_nonneg_right (neg_le_neg hc) (Nat.cast_nonneg _)
  · exact (by positivity : 0 ≤ C' * M * Real.exp (3*c')).trans hC

end GapSeamIncrement

open GapSeamIncrement in
/-- Matched increments of the two vertex energies, P2:L5819–5825. -/
theorem GapSeamIncrement.proof_of (hIncr : CalSamplingIncrements.Stmt)
    (hLaw : CalSamplingLaw.Stmt) : GapSeamIncrement.Stmt := by
  intro r hr
  have hK : 2 ≤ r.t.mesh := hr.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨H₁,hH₁,hI⟩ := hIncr r hr
  obtain ⟨H₂,_,hS⟩ := GapSeamSpin.proof r hr
  refine ⟨max H₁ H₂,hH₁.trans (le_max_left _ _),?_⟩
  intro H hH
  obtain ⟨C₁,c₁,hC₁,hc₁,hI⟩ := hI H ((le_max_left _ _).trans hH) 0
  obtain ⟨C₂,c₂,β₀,l₀,hC₂,hc₂,hβ₀,hS⟩ := hS H ((le_max_right _ _).trans hH)
  let d₀ := max 4 (l₀+3)
  let c := min c₁ c₂
  let Csmall := 2*C₁*Real.exp (c*d₀)
  let Cbig := C₂ * ((4*(r.t.mesh+1)^2 : ℕ) : ℝ) * Real.exp (3*c₂)
  let C := max C₁ (max Csmall Cbig)
  have hc : 0 < c := lt_min hc₁ hc₂
  have leC₁ : C₁ ≤ C := le_max_left _ _
  have leCs : Csmall ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have leCb : Cbig ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,c,β₀,hC₁.trans_le leC₁,hc,hβ₀,?_⟩
  intro s hs D hsH hsβ E E' hE hE' hmS hmat _ _ hm hm' v v'
  have hw := vertex_width hE (Fin.last s.J)
  have hw' := vertex_width hE' (Fin.last s.J)
  have h₁ : v.increments C₁ c₁ := increments_of_weighted v hw
    (hI s hs D hsH false E hE (Fin.last _) (by simp [Cal.depth])).2
  have h₂ : v'.increments C₁ c₁ := increments_of_weighted v' hw'
    (hI s hs D hsH true E' hE' (Fin.last _) (by simp [Cal.depth])).2
  refine ⟨hw, increments_mono h₁ hC₁.le leC₁ (min_le_left _ _),
    increments_mono h₂ hC₁.le leC₁ (min_le_left _ _), ?_⟩
  intro o o' h _ _ _ i z z' u hz
  let d := seamDepth o i
  by_cases hd : d < d₀
  · exact (bounded_depth hC₁.le hc.le hd.le (h₁.1 z _ u) (h₂.1 z' _ u)).trans
      (mul_le_mul_of_nonneg_right leCs (Real.exp_pos _).le)
  let := s.levelNeZero hs false (Fin.last s.J)
  let := s.levelNeZero hs true (Fin.last s.J)
  obtain ⟨hside,hfull⟩ := reference_side hs
  have hk : 2 ≤ s.mesh := hE.1.2.2.1.symm ▸ hK
  obtain ⟨P,hPd,hP,hx,hx'⟩ := meshPatch_of_square hk hfull hside o o' i
    (show 4 ≤ d by dsimp [d₀] at hd; omega) le_rfl z z' hz
  obtain ⟨m,hm₀,hal,he⟩ := P.exists_match
  have had := sampling_facts hLaw hr hE (Fin.last s.J)
  have had' := sampling_facts hLaw hr hE' (Fin.last s.J)
  have hl : l₀ ≤ P.radius := by
    change l₀ ≤ P.depth-3
    rw [hPd]
    dsimp [d₀] at hd
    omega
  have hAd := P.update_agrees hP u
  have hsp := hS s hs D hsH hsβ E E' hE hE' hmat
    P.changed P.changed' P.radius P.changed_nonempty hl m hm₀ hal
    (Cal.output E.samplers z) (Cal.output E.samplers (Function.update z P.center u))
    (Cal.output E'.samplers z') (Cal.output E'.samplers (Function.update z' P.target u))
    (had.admissible z) (had.admissible _) (had'.admissible z') (had'.admissible _)
    (fun y hy => had.unchanged z P.center u y hy)
    (fun y hy => had'.unchanged z' P.target u y hy)
    (fun y => by rw [he, ← hmS]; exact P.output_agrees E.samplers hP y.property)
    (fun y => by rw [he, ← hmS]; exact P.output_agrees E.samplers hAd y.property)
  change Site (s.sideAt false (Fin.last s.J) / s.mesh) (s.sideAt false (Fin.last s.J) / s.mesh) at o
  change Site (s.sideAt true (Fin.last s.J) / s.mesh) (s.sideAt true (Fin.last s.J) / s.mesh) at o'
  change Vertices (s.sideAt false (Fin.last s.J)) s.mesh s.n at z
  change Vertices (s.sideAt true (Fin.last s.J)) s.mesh s.n at z'
  change |(energy E.samplers (E.W r.t (Fin.last _)) r.a₂ r.cut
      (Function.update z (o + gridPoint (s.sideAt false (Fin.last s.J)/s.mesh) i.1.val i.2.val) u) -
    energy E.samplers (E.W r.t (Fin.last _)) r.a₂ r.cut z) -
    (energy E'.samplers (E'.W r.t (Fin.last _)) r.a₂ r.cut
      (Function.update z'
        (o' + gridPoint (s.sideAt true (Fin.last s.J)/s.mesh) i.1.val i.2.val) u) -
    energy E'.samplers (E'.W r.t (Fin.last _)) r.a₂ r.cut z')| ≤ C * Real.exp (-c*d)
  rw [← hx, ← hx', ← hmS, P.energy_increment hP u]
  rw [← hmS] at hsp
  refine hsp.trans ?_
  change C₂ * P.changed.card * Real.exp (-c₂ * ((P.depth-3 : ℕ) : ℝ)) ≤ _
  rw [hPd]
  refine large_depth hC₂.le (min_le_right _ _) (by dsimp [d₀] at hd; omega)
    P.changed_card ?_
  rwa [hE.1.2.2.1]

end SigmaModel
