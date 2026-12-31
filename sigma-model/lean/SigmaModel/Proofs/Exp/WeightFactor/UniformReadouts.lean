module

public import SigmaModel.Proofs.Exp.WeightFactor.UniformJets
public import SigmaModel.Proofs.Exp.WeightFactor.JetPairs
public import SigmaModel.Proofs.Exp.WeightFactor.SmoothMatrix

/-! # Uniform readout of finite arrays and smooth compact functions (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor.UniformJets

open LiftFlatScore Filter Set
open scoped Topology Matrix.Norms.Operator

variable {P Q E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r : ℕ} {d : P → ℝ}

theorem reindex {f g : P → E → V} (h : UniformJets r d f g) (q : Q → P) :
    UniformJets r (d ∘ q) (f ∘ q) (g ∘ q) := by
  obtain ⟨B,L,hB,hL,H⟩ := h
  exact ⟨B,L,hB,hL,fun p => H (q p)⟩

theorem congr {f g f' g' : P → E → V} (h : UniformJets r d f g)
    (hf : ∀ p, f' p =ᶠ[nhds 0] f p) (hg : ∀ p, g' p =ᶠ[nhds 0] g p) :
    UniformJets r d f' g' := by
  obtain ⟨B,L,hB,hL,H⟩ := h
  exact ⟨B,L,hB,hL,fun p => ⟨(H p).1.congr (hf p),(H p).2.1.congr (hg p),
    (H p).2.2.congr ((hf p).sub (hg p))⟩⟩

theorem map {f g : P → E → V} (h : UniformJets r d f g) (A : V →L[ℝ] W) :
    UniformJets r d (fun p z => A (f p z)) (fun p z => A (g p z)) := by
  obtain ⟨B,L,hB,hL,H⟩ := h
  refine ⟨‖A‖*B,‖A‖*L,by positivity,by positivity,fun p => ?_⟩
  refine ⟨(H p).1.map A,(H p).2.1.map A,?_⟩
  have hA := (H p).2.2.map A
  simpa only [Function.comp_def,map_sub,mul_assoc] using hA

/-- Composition with a common readout on a fixed compact convex parameter set. -/
theorem compact_comp [CompleteSpace W] {f g : P → E → V} (h : UniformJets r d f g)
    (F : V → W) (S : Set V) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hF : ∀ y ∈ S, ContDiffAt ℝ (r+1 : ℕ) F y)
    (hf : ∀ p, f p 0 ∈ S) (hg : ∀ p, g p 0 ∈ S) :
    UniformJets r d (fun p z => F (f p z)) (fun p z => F (g p z)) := by
  obtain ⟨B,L,hB,hL,H⟩ := h
  obtain ⟨M,hM,hMF⟩ := LiftFlatScore.JetAt.compact hS (fun y hy =>
    (hF y hy).of_le (show (r : WithTop ℕ∞) ≤ (r+1 : ℕ) by exact_mod_cast Nat.le_succ r))
  obtain ⟨C,hC,hCD⟩ := compact_composition_difference (E := E) r F S hS hconv hF B hB
  refine ⟨r.factorial*M*(max 1 B)^r,C*L,by positivity,by positivity,fun p => ?_⟩
  refine ⟨(H p).1.comp (hMF _ (hf p)),(H p).2.1.comp (hMF _ (hg p)),?_⟩
  simpa only [mul_assoc] using (hCD (f p) (g p) 0 (L*d p) (hf p) (hg p)
    (H p).1 (H p).2.1 (H p).2.2)

/-- A finite array of uniformly comparable matrix entries is uniformly comparable in row norm. -/
theorem matrix {ι : Type} [Fintype ι] [DecidableEq ι] {f g : P → E → Matrix ι ι ℝ}
    (hd : ∀ p, 0 ≤ d p)
    (h : ∀ i j, UniformJets r d (fun p z => f p z i j) (fun p z => g p z i j)) :
    UniformJets r d f g := by
  classical
  choose B L hB hL H using h
  let B' := ∑ i, ∑ j, B i j
  let L' := ∑ i, ∑ j, L i j
  have hB' : 0 ≤ B' := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB i j
  have hL' : 0 ≤ L' := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hL i j
  have hb (i j : ι) : B i j ≤ B' :=
    (Finset.single_le_sum (fun k _ => hB i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hB i j) (Finset.mem_univ i))
  have hl (i j : ι) : L i j ≤ L' :=
    (Finset.single_le_sum (fun k _ => hL i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hL i j) (Finset.mem_univ i))
  refine ⟨(Fintype.card ι : ℝ)*B',(Fintype.card ι : ℝ)*L',
    by positivity,by positivity,fun p => ?_⟩
  refine ⟨matrix_jet hB' (fun i j => (H i j p).1.mono (hb i j)),
    matrix_jet hB' (fun i j => (H i j p).2.1.mono (hb i j)),?_⟩
  have hh := matrix_jet (f := fun z => f p z-g p z) (x := 0) (r := r)
    (B := L'*d p) (mul_nonneg hL' (hd p)) (fun i j => by
      simpa only [Matrix.sub_apply] using
        (H i j p).2.2.mono (mul_le_mul_of_nonneg_right (hl i j) (hd p)))
  simpa only [mul_assoc] using hh

end SigmaModel.WeightFactor.UniformJets
