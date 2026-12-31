module

public import SigmaModel.Proofs.Step.Orbit.TurnLoad
public import SigmaModel.Proofs.Step.Contraction.Keys

/-! Square covariance of the old keys and the two affine tests, L1859–L1864. -/

@[expose] public section

namespace SigmaModel.Contraction

open Classical OrbitSupport

private def inverseCode (γ : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (γ.1, if γ.1 then γ.2.2 else γ.2.1, if γ.1 then γ.2.1 else γ.2.2)

private theorem sym_coord (γ : Bool × Bool × Bool) (x : Lattice) :
    symMap γ x =
      ![(if γ.2.1 then -1 else 1) * (if γ.1 then x 1 else x 0),
        (if γ.2.2 then -1 else 1) * if γ.1 then x 0 else x 1] := by
  rcases γ with ⟨a,b,c⟩
  funext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp [symMap, toLattice, toPlane, sqMap, coordInt] <;> exact Int.cast_id

private theorem sym_inv (γ : Bool × Bool × Bool) (x : Lattice) :
    symMap (inverseCode γ) (symMap γ x) = x := by
  rcases γ with ⟨a,b,c⟩
  ext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> simp [sym_coord, inverseCode]

private theorem turn_inv (γ : Bool × Bool × Bool) (x y : Lattice) :
    turnAt (inverseCode γ) x (turnAt γ x y) = y := by
  unfold turnAt
  rw [add_sub_cancel_left, sym_inv, add_sub_cancel]

private theorem edge_sym_formula (γ : Bool × Bool × Bool) (e : EdgeOf Lattice) :
    let i := if γ.1 then 1 - e.2 else e.2
    symEdge γ e = (if (if i = 0 then γ.2.1 else γ.2.2) then
      symMap γ (Periods.plane.tip e) else symMap γ e.1, i) := by
  rcases γ with ⟨a,b,c⟩
  rcases e with ⟨x,i⟩
  fin_cases i <;> cases a <;> cases b <;> cases c <;> rfl

private theorem edge_sym_inv (γ : Bool × Bool × Bool) (e : EdgeOf Lattice) :
    symEdge (inverseCode γ) (symEdge γ e) = e := by
  rcases γ with ⟨a,b,c⟩
  rcases e with ⟨x,i⟩
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    simp only [edge_sym_formula, inverseCode] <;>
    simp [sym_coord, Periods.tip, Periods.plane, Periods.step, unitStep, Pi.add_apply] <;>
    ext j <;> fin_cases j <;> simp [Matrix.vecHead, Matrix.vecTail]

private theorem turn_edge_inv (γ : Bool × Bool × Bool) (x : Lattice) (e : EdgeOf Lattice) :
    turnEdgeAt (inverseCode γ) x (turnEdgeAt γ x e) = e := by
  unfold turnEdgeAt
  rw [add_sub_cancel_left, ← Prod.eta (symEdge γ (e.1 - x, e.2)), edge_sym_inv]
  simp

noncomputable def turnKey (γ : Bool × Bool × Bool) (x : Lattice) (k : Key Lattice) :
    Key Lattice := (k.1.image (turnAt γ x), k.2.image (turnEdgeAt γ x))

theorem turnKey_inj (γ : Bool × Bool × Bool) (x : Lattice) :
    Function.Injective (turnKey γ x) := by
  have h₁ : Function.Injective (turnAt γ x) :=
    (show Function.LeftInverse (turnAt (inverseCode γ) x) (turnAt γ x) from
      turn_inv γ x).injective
  have h₂ : Function.Injective (turnEdgeAt γ x) :=
    (show Function.LeftInverse (turnEdgeAt (inverseCode γ) x) (turnEdgeAt γ x) from
      turn_edge_inv γ x).injective
  intro k l h
  exact Prod.ext (Finset.image_injective h₁ (congrArg Prod.fst h))
    (Finset.image_injective h₂ (congrArg Prod.snd h))

theorem turnKey_valid (γ : Bool × Bool × Bool) (x : Lattice) (k : Key Lattice)
    (hk : ValidKey Periods.plane x k) : ValidKey Periods.plane x (turnKey γ x k) := by
  unfold ValidKey
  rw [show (turnKey γ x k).2 = k.2.image (turnEdgeAt γ x) from rfl, turn_sites]
  exact ⟨Finset.mem_image.mpr ⟨x, hk.1, turnAt_self γ x⟩,
    Finset.image_subset_image hk.2.1, turn_connected γ x hk.2.2⟩

theorem old_covariant {𝕜 : Type} [RCLike 𝕜] {n r M : ℕ} {u δ κ : ℝ}
    {D : BulkPart 𝕜 n} {sym : Finset (Bool × Bool × Bool)}
    (hD : D.IsRegular sym r M u 32 δ κ) (γ : Bool × Bool × Bool) (hγ : γ ∈ sym)
    (x : Lattice) (k : Key Lattice) (q : Config Lattice n) :
    D.smooth x (turnKey γ x k).1 (turnKey γ x k).2 q =
      D.smooth x k.1 k.2 (fun y => q (turnAt γ x y)) := by
  have h₁ := (hD.translate (-x) x k.1 k.2
    (fun y => q (x + symMap γ y))).1
  have h₂ := (hD.square γ hγ (0 : Lattice) (k.1.image (· + -x))
    (k.2.image fun e => (e.1 + -x, e.2)) (fun y => q (y + x))).1
  have h₃ := (hD.translate x (symMap γ 0)
    ((k.1.image (· + -x)).image (symMap γ))
    ((k.2.image fun e => (e.1 + -x,e.2)).image (symEdge γ)) q).1
  have hz : symMap γ 0 = 0 := by rw [sym_coord]; simp
  rw [hz, zero_add] at h₃
  rw [hz] at h₂
  rw [add_neg_cancel] at h₁
  have hp : (((k.1.image (· + -x)).image (symMap γ)).image (· + x)) =
      (turnKey γ x k).1 := by
    simp only [turnKey, Finset.image_image]
    congr 1
    funext y
    simp only [Function.comp_apply, turnAt, sub_eq_add_neg, add_comm x]
  have he : (((k.2.image fun e => (e.1 + -x, e.2)).image (symEdge γ)).image
      fun e => (e.1 + x, e.2)) = (turnKey γ x k).2 := by
    simp only [turnKey, Finset.image_image]
    congr 1
    funext e
    simp only [Function.comp_apply, turnEdgeAt, sub_eq_add_neg, add_comm x]
  rw [hp, he] at h₃
  rw [h₃, h₂]
  simpa only [turnAt, sub_eq_add_neg, add_comm x] using h₁

theorem both_affine {𝕜 : Type} [RCLike 𝕜] {n r M : ℕ} {u δ κ : ℝ}
    {D : BulkPart 𝕜 n} {sym : Finset (Bool × Bool × Bool)}
    (hD : D.IsRegular sym r M u 32 δ κ) (hsym : sym = Finset.univ ∨ sym = turnCodes)
    (o : Lattice) (k : Key Lattice) (e v : Amb n) (h : IsFrame e v) :
    D.smooth o k.1 k.2 (fun _ => tilt h 0) = 0 ∧
    ∀ μ, iteratedDeriv 2 (fun t : ℝ => D.smooth o k.1 k.2
      (fun x => tilt h (t * (x μ - o μ : ℤ)))) 0 = 0 := by
  refine ⟨(hD.affine o k.1 k.2 e v h).1, ?_⟩
  intro μ
  fin_cases μ
  · exact (hD.affine o k.1 k.2 e v h).2
  · let γ : Bool × Bool × Bool := (true, false, true)
    have hγ : γ ∈ sym := by
      rcases hsym with hsym | hsym <;> rw [hsym]
      · exact Finset.mem_univ _
      · decide
    have h' := (hD.affine (symMap γ o) (k.1.image (symMap γ))
      (k.2.image (symEdge γ)) e v h).2
    have hf : (fun t : ℝ => D.smooth (symMap γ o) (k.1.image (symMap γ))
        (k.2.image (symEdge γ)) (fun x => tilt h (t * (x 0 - symMap γ o 0 : ℤ)))) =
        fun t : ℝ => D.smooth o k.1 k.2 (fun x => tilt h (t * (x 1 - o 1 : ℤ))) := by
      funext t
      exact (hD.square γ hγ o k.1 k.2
        (fun x => tilt h (t * (x 0 - symMap γ o 0 : ℤ)))).1
    rwa [hf] at h'

end SigmaModel.Contraction
