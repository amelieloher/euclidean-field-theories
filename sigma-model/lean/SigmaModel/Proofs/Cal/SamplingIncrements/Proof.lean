module

public import SigmaModel.Statements.Cal.Reference
public import SigmaModel.Statements.Cal.Sampling
import SigmaModel.Proofs.Cal.SamplingIncrements.Spin
import SigmaModel.Proofs.Cal.SamplingIncrements.Blocks

/-!
# CalSamplingIncrements from CalSamplingLaw

l.cal.sampling, the energy bounds (P2:L4586–4592, L4606). For vertex arrays the terminal energy
is `W ∘ F` minus the logarithms of the piece normalisers. One vertex changes the sampled field on
its four faces and the normalisers next to it. For two distant vertices the field changes are
disjoint, the normaliser terms cancel and the increments of `W` almost add.

The lower bound of the piece normalisers belongs to the fixed mesh, chord bound and cutoff, not to
the samplers, so it is chosen once for all reference experiments.
-/

public section

namespace SigmaModel

open MeasureTheory Compact Stiff Cal CalSamplingIncrements

namespace CalSamplingIncrements

/-- A lower bound for all admissible piece normalisers at a given mesh. -/
private def PieceLower (n K : ℕ) (a₂ : ℝ) (cut : PassProfile 1 2) (c : ℝ) : Prop :=
  ∀ a b : ℕ, K ≤ a → a ≤ 2*K → (b = 0 ∨ K ≤ b ∧ b ≤ 2*K) →
    ∀ v : Config (boundary a b) n, boundaryAdmissible K v → c ≤ pieceZ K a₂ cut v

private theorem abs_log_le {c x : ℝ} (hc : 0 < c) (h₀ : c ≤ x) (h₁ : x ≤ 1) :
    |Real.log x| ≤ |Real.log c| := by
  have hx : 0 < x := hc.trans_le h₀
  rw [abs_of_nonpos (Real.log_nonpos hx.le h₁),
    abs_of_nonpos (Real.log_nonpos hc.le (h₀.trans h₁))]
  exact neg_le_neg (Real.log_le_log hc h₀)

end CalSamplingIncrements

/-- l.cal.sampling, the single-site and mixed energy increments, P2:L4586–4592, L4606. -/
theorem CalSamplingIncrements.proof_of (law : CalSamplingLaw.Stmt) :
    CalSamplingIncrements.Stmt := by
  intro r hr
  obtain ⟨H₀, hH₀, hspin⟩ := spin_increments r hr
  refine ⟨H₀, hH₀, fun H hH k => ?_⟩
  obtain ⟨B₁, B₂, c, hB₁, hB₂, hc, hspin⟩ := hspin H hH k
  have hn : 3 ≤ r.n := hr.1
  have hmesh : 2 ≤ r.t.mesh := hr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ha₂ : 8 < r.a₂ := hr.2.2.2.2.2.2.2.2.2.2.2.1
  -- the lower bound of the normalisers
  by_cases hlow : ∃ cK : ℝ, 0 < cK ∧ PieceLower r.n r.t.mesh r.a₂ r.cut cK
  swap
  · refine ⟨1, 1, one_pos, one_pos, fun s hs D _ ref E hE => (hlow ?_).elim⟩
    obtain ⟨cE, hcE, hS⟩ := hE.2.2.1
    rw [← hE.1.1, ← hE.1.2.2.1]
    exact ⟨cE, hcE, fun a b h₁ h₂ h₃ v hv => ((hS a b h₁ h₂ h₃).2 v hv).1⟩
  obtain ⟨cK, hcK, hlow⟩ := hlow
  set L : ℝ := |Real.log cK| with hL
  have hL0 : 0 ≤ L := abs_nonneg _
  set M : ℝ := B₁ + 8 * (3 * L) with hM
  have hM0 : 0 ≤ M := by positivity
  set near : ℝ := Real.exp (c * (r.s₀+20 : ℕ)) * (2 * M) with hnear
  have hnear0 : 0 ≤ near := by positivity
  refine ⟨M + near + B₂ + 1, c, by positivity, hc, ?_⟩
  intro s hs D hsH ref E hE i hdep _ A
  obtain ⟨hsn, -, hsmesh, -, -, hlegal, -⟩ := hE.1
  let := s.levelNeZero hs ref i
  obtain ⟨W, hW, hWE, hW₁, hW₂⟩ := hspin s hs D hsH ref E hE i hdep
  -- the sampling law at the uniform lower bound
  have hS : E.samplers.PiecesValid s.mesh r.a₂ r.cut cK := by
    obtain ⟨cE, -, hS⟩ := hE.2.2.1
    intro a b h₁ h₂ h₃
    refine ⟨(hS a b h₁ h₂ h₃).1, fun v hv => ?_⟩
    obtain ⟨-, hZ, hmap, hseed⟩ := (hS a b h₁ h₂ h₃).2 v hv
    refine ⟨?_, hZ, hmap, hseed⟩
    rw [← hsn, ← hsmesh] at hlow
    exact hlow a b h₁ h₂ h₃ v hv
  have hlaw := law s.n (hsn ▸ hn) s.mesh (s.sideAt ref i) (hsmesh ▸ hmesh)
    (hsmesh ▸ hlegal ref i (Nat.lt_succ_iff.mp i.isLt)) r.a₂ r.cut ha₂.le cK hcK
    E.samplers hS (fun _ => 0) measurable_const ⟨0, by simp⟩
  obtain ⟨hF, hzero, -, -, hall, hsame⟩ := hlaw
  have hadm (ω : VArray s ref i) := (hall ω).1
  have hA (ω : VArray s ref i) : A ω =
      W (Cal.output E.samplers ω) - ∑ y, logPieces E.samplers r.a₂ r.cut ω y := by
    rw [← hWE _ (hadm ω)]
    exact energy_eq_logPieces E.samplers r.a₂ r.cut (E.W r.t i) ω
  have hAm : Measurable A := by
    have h : A = fun ω => W (Cal.output E.samplers ω) +
        energy (K := s.mesh) E.samplers (fun _ => 0) r.a₂ r.cut ω := by
      funext ω
      rw [hA, energy_eq_logPieces, zero_sub, sub_eq_add_neg]
    rw [h]
    exact (hW.comp hF).add hzero
  have hbound (ω : VArray s ref i) (y) : |logPieces E.samplers r.a₂ r.cut ω y| ≤ 3 * L := by
    obtain ⟨-, -, hside, hface⟩ := hall ω
    exact abs_logPieces_le E.samplers r.a₂ r.cut ω y
      (fun j => abs_log_le hcK (hside y j).1 (hside y j).2)
      (abs_log_le hcK (hface y).1 (hface y).2)
  -- one vertex changes the field on its four faces only
  have hoff (ω : VArray s ref i) (z) (u : Vertex s.n) :
      ∀ x ∉ incident (R := s.sideAt ref i) (K := s.mesh) z,
        Cal.output E.samplers ω x = Cal.output E.samplers (Function.update ω z u) x := by
    intro x hx
    refine hsame {z} ω (Function.update ω z u) (fun y hy => ?_) x ?_
    · rw [Function.update_of_ne (Finset.notMem_singleton.mp hy)]
    · simpa [incidentSet] using hx
  have single (ω : VArray s ref i) (z) (u : Vertex s.n) :
      |A (Function.update ω z u) - A ω| ≤ M := by
    rw [hA, hA, sub_sub_sub_comm]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact hW₁ z _ _ (hadm _) (hadm _) (hoff ω z u)
    · exact logPieces_single E.samplers r.a₂ r.cut hbound ω z u
  refine ⟨hAm, fun ω z w u v hzw => ?_⟩
  intro ωz ωw ωzw
  have hcomm : ωzw = Function.update ωw z u := Function.update_comm hzw _ _ _
  have hfirst : |A ωz - A ω| ≤ M := single ω z u
  set δ := siteDist z w with hδ
  by_cases hfar : r.s₀+20 ≤ δ
  · have hfour : 4 < siteDist z w := by omega
    have hpieces := logPieces_mixed E.samplers r.a₂ r.cut ω hfour u v
    have hmix : |A ωzw - A ωw - A ωz + A ω| ≤ B₂ * Real.exp (-c * δ) := by
      have h := hW₂ z w hfar (Cal.output E.samplers ω) (Cal.output E.samplers ωz)
        (Cal.output E.samplers ωw) (Cal.output E.samplers ωzw) (hadm _) (hadm _) (hadm _)
        (hadm _) (hoff ω z u) (by rw [hcomm]; exact hoff ωw z u) (hoff ω w v) (hoff ωz w v)
      have e : A ωzw - A ωw - A ωz + A ω =
          W (Cal.output E.samplers ωzw) - W (Cal.output E.samplers ωw) -
            W (Cal.output E.samplers ωz) + W (Cal.output E.samplers ω) := by
        simp only [hA]
        linear_combination -hpieces
      rw [e]
      exact h
    have hprod : Real.exp (c * δ) * |A ωzw - A ωw - A ωz + A ω| ≤ B₂ := by
      refine (mul_le_mul_of_nonneg_left hmix (Real.exp_nonneg _)).trans_eq ?_
      rw [mul_left_comm, ← Real.exp_add, show c * δ + -c * δ = 0 by ring, Real.exp_zero,
        mul_one]
    linarith
  · have h₃ : |A ωzw - A ωw| ≤ M := by
      rw [hcomm]
      exact single ωw z u
    have hmix : |A ωzw - A ωw - A ωz + A ω| ≤ 2 * M := by
      rw [show A ωzw - A ωw - A ωz + A ω = (A ωzw - A ωw) - (A ωz - A ω) by ring]
      exact (abs_sub _ _).trans ((add_le_add h₃ hfirst).trans_eq (by ring))
    have hexp : Real.exp (c * δ) ≤ Real.exp (c * (r.s₀+20 : ℕ)) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc.le)
      exact_mod_cast (not_le.mp hfar).le
    have hprod : Real.exp (c * δ) * |A ωzw - A ωw - A ωz + A ω| ≤ near :=
      mul_le_mul hexp hmix (abs_nonneg _) (Real.exp_nonneg _)
    linarith

end SigmaModel
