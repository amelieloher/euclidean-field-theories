module

public import SigmaModel.Proofs.Exp.WeightFactor.LinearJets

/-! # Algebra of uniformly bounded nearby jets for the finite factors (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open LiftFlatScore

variable {P E V W Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Families of pairs have a common finite jet bound and a linear difference modulus. -/
@[expose] def UniformJets (r : ℕ) (d : P → ℝ) (f g : P → E → V) : Prop :=
  ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ ∀ p,
    JetAt r (f p) 0 B ∧ JetAt r (g p) 0 B ∧
      JetAt r (fun z => f p z - g p z) 0 (L*d p)

namespace UniformJets

variable {r : ℕ} {d : P → ℝ}

theorem of_common {f : P → E → V} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p, JetAt r (f p) 0 B) : UniformJets r d f f := by
  refine ⟨B,0,hB,le_rfl,fun p => ⟨hf p,hf p,?_⟩⟩
  simpa only [sub_self, zero_mul, norm_zero] using (JetAt.const (E := E) r (0 : V) 0)

theorem const {f g : P → V} {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hf : ∀ p, ‖f p‖ ≤ B) (hg : ∀ p, ‖g p‖ ≤ B)
    (hd : ∀ p, ‖f p-g p‖ ≤ L*d p) :
    UniformJets r d (fun p (_ : E) => f p) (fun p _ => g p) :=
  ⟨B,L,hB,hL,fun p => ⟨(JetAt.const r (f p) 0).mono (hf p),
    (JetAt.const r (g p) 0).mono (hg p), (JetAt.const r (f p-g p) 0).mono (hd p)⟩⟩

theorem add {f g f' g' : P → E → V} (hf : UniformJets r d f g)
    (hf' : UniformJets r d f' g') :
    UniformJets r d (fun p z => f p z + f' p z) (fun p z => g p z + g' p z) := by
  obtain ⟨B,L,hB,hL,h⟩ := hf
  obtain ⟨B',L',hB',hL',h'⟩ := hf'
  refine ⟨B+B',L+L',by positivity,by positivity,fun p => ?_⟩
  refine ⟨(h p).1.add (h' p).1,(h p).2.1.add (h' p).2.1,?_⟩
  have he : (fun z => f p z + f' p z - (g p z + g' p z)) =
      fun z => (f p z-g p z)+(f' p z-g' p z) := by funext z; abel
  rw [he, add_mul]
  exact (h p).2.2.add (h' p).2.2

theorem sub {f g f' g' : P → E → V} (hf : UniformJets r d f g)
    (hf' : UniformJets r d f' g') :
    UniformJets r d (fun p z => f p z - f' p z) (fun p z => g p z - g' p z) := by
  obtain ⟨B,L,hB,hL,h⟩ := hf
  obtain ⟨B',L',hB',hL',h'⟩ := hf'
  refine ⟨B+B',L+L',by positivity,by positivity,fun p => ?_⟩
  refine ⟨(h p).1.sub (h' p).1,(h p).2.1.sub (h' p).2.1,?_⟩
  have he : (fun z => f p z - f' p z - (g p z - g' p z)) =
      fun z => (f p z-g p z)-(f' p z-g' p z) := by funext z; abel
  rw [he, add_mul]
  exact (h p).2.2.sub (h' p).2.2

theorem bilinear {f g : P → E → V} {f' g' : P → E → W}
    (hf : UniformJets r d f g) (hf' : UniformJets r d f' g')
    (T : V →L[ℝ] W →L[ℝ] Z) :
    UniformJets r d (fun p z => T (f p z) (f' p z)) (fun p z => T (g p z) (g' p z)) := by
  obtain ⟨B,L,hB,hL,h⟩ := hf
  obtain ⟨B',L',hB',hL',h'⟩ := hf'
  let c := (2:ℝ)^r * ‖T‖
  refine ⟨c*B*B',c*(L*B'+B*L'),by positivity,by positivity,fun p => ?_⟩
  refine ⟨(h p).1.bilinear (h' p).1 T, (h p).2.1.bilinear (h' p).2.1 T,?_⟩
  have he : (fun z => T (f p z) (f' p z) - T (g p z) (g' p z)) =
      fun z => T (f p z-g p z) (f' p z) + T (g p z) (f' p z-g' p z) := by
    funext z
    simp only [map_sub, sub_apply]
    abel
  rw [he]
  have H := ((h p).2.2.bilinear (h' p).1 T).add ((h p).2.1.bilinear (h' p).2.2 T)
  convert H using 1
  dsimp [c]
  ring

theorem mul {f g f' g' : P → E → ℝ} (hf : UniformJets r d f g)
    (hf' : UniformJets r d f' g') :
    UniformJets r d (fun p z => f p z * f' p z) (fun p z => g p z * g' p z) :=
  hf.bilinear hf' (ContinuousLinearMap.mul ℝ ℝ)

theorem smul {f g : P → E → ℝ} {f' g' : P → E → V} (hf : UniformJets r d f g)
    (hf' : UniformJets r d f' g') :
    UniformJets r d (fun p z => f p z • f' p z) (fun p z => g p z • g' p z) :=
  hf.bilinear hf' (ContinuousLinearMap.lsmul ℝ ℝ)

theorem inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g f' g' : P → E → H} (hf : UniformJets r d f g)
    (hf' : UniformJets r d f' g') :
    UniformJets r d (fun p z => inner ℝ (f p z) (f' p z))
      (fun p z => inner ℝ (g p z) (g' p z)) :=
  hf.bilinear hf' (innerSL ℝ)

theorem normSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : P → E → H} (hf : UniformJets r d f g) :
    UniformJets r d (fun p z => ‖f p z‖^2) (fun p z => ‖g p z‖^2) := by
  simpa only [real_inner_self_eq_norm_sq] using hf.inner hf

theorem sum {I : Type*} (S : Finset I) {f g : I → P → E → V}
    (h : ∀ i ∈ S, UniformJets r d (f i) (g i)) :
    UniformJets r d (fun p z => ∑ i ∈ S, f i p z) (fun p z => ∑ i ∈ S, g i p z) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact of_common le_rfl (fun _ => by simpa using JetAt.const r (0 : V) (0 : E))
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end UniformJets
end SigmaModel.WeightFactor
