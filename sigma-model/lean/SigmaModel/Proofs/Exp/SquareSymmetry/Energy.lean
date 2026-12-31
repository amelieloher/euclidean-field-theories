module

public import SigmaModel.Defs.Obs.Energy

/-!
# Signed relabeling of EnergyData (L1210–L1224, L1752).

Rows and directed gradients acquire an orientation sign, while the energy terms are scalars.
-/

@[expose] public section

namespace SigmaModel.ExpSquareSymmetry

/-- An equivalence of finite coordinates with orientation signs. -/
structure SignedEquiv (I J : Type) where
  equiv : I ≃ J
  sign : I → ℝ
  sq : ∀ i, sign i * sign i = 1

namespace SignedEquiv

variable {I J R S : Type} (e : SignedEquiv I J) (f : SignedEquiv R S)

theorem abs_sign (i : I) : |e.sign i| = 1 := by
  have h := e.sq i
  rcases le_total 0 (e.sign i) with hpos | hneg
  · rw [abs_of_nonneg hpos]; nlinarith
  · rw [abs_of_nonpos hneg]; nlinarith

def tag : SignedEquiv (Fin 2 × I) (Fin 2 × J) :=
  ⟨(Equiv.refl _).prodCongr e.equiv, fun i => e.sign i.2, fun i => e.sq i.2⟩

def sum : SignedEquiv (I ⊕ R) (J ⊕ S) :=
  ⟨Equiv.sumCongr e.equiv f.equiv, Sum.elim e.sign f.sign,
    fun i => by cases i <;> simp [e.sq, f.sq]⟩

def unsigned (g : I ≃ J) : SignedEquiv I J :=
  ⟨g, fun _ => 1, fun _ => one_mul _⟩

variable [Fintype R] [Fintype S] {V : Type} [AddCommGroup V] [Module ℝ V]

theorem sum_smul (K : I → R → ℝ) (K' : J → S → ℝ) (v : R → V) (v' : S → V)
    (hK : ∀ i j, K' (e.equiv i) (f.equiv j) = e.sign i * f.sign j * K i j)
    (hv : ∀ j, v' (f.equiv j) = f.sign j • v j) (i : I) :
    ∑ j, K' (e.equiv i) j • v' j = e.sign i • ∑ j, K i j • v j := by
  classical
  rw [← f.equiv.sum_comp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hK, hv, smul_smul, smul_smul]
  congr 1
  calc
    _ = e.sign i * K i j * (f.sign j * f.sign j) := by ring
    _ = _ := by rw [f.sq, mul_one]

end SignedEquiv

section Energy

variable {E E' F F' Y Y' H H' : Type}
  [Fintype E] [Fintype E'] [Fintype F] [Fintype F'] [Fintype Y] [Fintype Y']
  [Fintype H] [Fintype H'] {n : ℕ}
  {D : EnergyData E F Y H n} {D' : EnergyData E' F' Y' H' n}
  (ee : SignedEquiv E E') (ef : SignedEquiv F F') (ey : Y ≃ Y') (eh : SignedEquiv H H')

/-- Equivariance of the regional energy data, including the signs of directed rows. -/
structure EnergyRelabel : Prop where
  c₀ : D'.c₀ = D.c₀
  d : D'.d = D.d
  u : D'.u = D.u
  u' : D'.u' = D.u'
  clip : D'.clip = D.clip
  root : ∀ e f, D'.root (ee.equiv e) (ee.equiv f) = ee.sign e * ee.sign f * D.root e f
  root' : ∀ e f, D'.root' (ef.equiv e) (ef.equiv f) = ef.sign e * ef.sign f * D.root' e f
  isoM : ∀ r t, D'.isoM ((ee.tag.sum (SignedEquiv.unsigned ey)).equiv r) (ef.tag.equiv t) =
    (ee.tag.sum (SignedEquiv.unsigned ey)).sign r * ef.tag.sign t * D.isoM r t
  isoN : ∀ r t, D'.isoN (eh.equiv r) (ef.tag.equiv t) =
    eh.sign r * ef.tag.sign t * D.isoN r t
  mask : ∀ e, D'.mask (ee.equiv e) = D.mask e
  mask' : ∀ e, D'.mask' (ef.equiv e) = D.mask' e
  grad : ∀ e, D'.grad (ee.equiv e) = ee.sign e • D.grad e
  grad' : ∀ e, D'.grad' (ef.equiv e) = ef.sign e • D.grad' e
  obs : ∀ y, D'.obs (ey y) = D.obs y

namespace EnergyRelabel

variable {ee ef ey eh} (h : EnergyRelabel (D := D) (D' := D') ee ef ey eh)
include h

omit [Fintype F] [Fintype F'] [Fintype Y] [Fintype Y'] [Fintype H] [Fintype H'] in
theorem X (r : Fin 2 × E) : D'.X (ee.tag.equiv r) = ee.tag.sign r • D.X r := by
  rcases r with ⟨i,e⟩
  change (if i = 0 then √D'.c₀ • D'.grad (ee.equiv e) else
    ∑ f, D'.root (ee.equiv e) f • D'.grad f) = ee.sign e • D.X (i,e)
  unfold EnergyData.X
  split_ifs
  · rw [h.c₀,h.grad,smul_comm]
  · exact ee.sum_smul ee D.root D'.root D.grad D'.grad h.root h.grad e

omit [Fintype E] [Fintype E'] [Fintype Y] [Fintype Y'] [Fintype H] [Fintype H'] in
theorem X' (r : Fin 2 × F) : D'.X' (ef.tag.equiv r) = ef.tag.sign r • D.X' r := by
  rcases r with ⟨i,e⟩
  change (if i = 0 then √D'.c₀ • D'.grad' (ef.equiv e) else
    ∑ f, D'.root' (ef.equiv e) f • D'.grad' f) = ef.sign e • D.X' (i,e)
  unfold EnergyData.X'
  split_ifs
  · rw [h.c₀,h.grad',smul_comm]
  · exact ef.sum_smul ef D.root' D'.root' D.grad' D'.grad' h.root' h.grad' e

omit [Fintype E] [Fintype E'] [Fintype F] [Fintype F'] [Fintype Y] [Fintype Y']
  [Fintype H] [Fintype H'] in
theorem long (e : F) : D'.Long (ef.equiv e) ↔ D.Long e := by
  simp [EnergyData.Long, h.clip, h.u', h.grad', norm_smul, Real.norm_eq_abs, ef.abs_sign]

omit [Fintype E] [Fintype E'] [Fintype Y] [Fintype Y'] [Fintype H] [Fintype H'] in
theorem zeta (r : Fin 2 × F) : D'.ζ (ef.tag.equiv r) = ef.tag.sign r • D.ζ r := by
  classical
  rcases r with ⟨i,e⟩
  change (if i = 0 then √D'.c₀ •
    (if D'.Long (ef.equiv e) then (D'.u' / ‖D'.grad' (ef.equiv e)‖) •
      D'.grad' (ef.equiv e) else D'.grad' (ef.equiv e)) else
      D'.mask' (ef.equiv e) • D'.X' (ef.tag.equiv (i,e))) = ef.sign e • D.ζ (i,e)
  unfold EnergyData.ζ
  simp only [h.c₀,h.long,h.u',h.grad',norm_smul,Real.norm_eq_abs,ef.abs_sign,one_mul,h.mask']
  split_ifs
  · rw [smul_comm (D.u' / ‖D.grad' e‖), smul_comm √D.c₀]
  · rw [smul_comm]
  · rw [h.X', smul_comm]
    rfl

omit [Fintype E] [Fintype E'] [Fintype Y] [Fintype Y'] [Fintype H] [Fintype H'] in
theorem zw (r : (Fin 2 × E) ⊕ Y) :
    D'.zw ((ee.tag.sum (SignedEquiv.unsigned ey)).equiv r) =
      (ee.tag.sum (SignedEquiv.unsigned ey)).sign r • D.zw r :=
  (ee.tag.sum (SignedEquiv.unsigned ey)).sum_smul ef.tag D.isoM D'.isoM D.ζ D'.ζ
    h.isoM h.zeta r

omit [Fintype E] [Fintype E'] [Fintype Y] [Fintype Y'] [Fintype H] [Fintype H'] in
theorem nzeta (r : H) : D'.Nζ (eh.equiv r) = eh.sign r • D.Nζ r :=
  eh.sum_smul ef.tag D.isoN D'.isoN D.ζ D'.ζ h.isoN h.zeta r

omit [Fintype E] [Fintype E'] [Fintype F] [Fintype F'] [Fintype Y] [Fintype Y']
  [Fintype H] [Fintype H'] h in
private theorem norm_sign {I J : Type} (e : SignedEquiv I J) (i : I) (v : Amb n) :
    ‖e.sign i • v‖ = ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, e.abs_sign, one_mul]

omit [Fintype E] [Fintype E'] [Fintype F] [Fintype F'] [Fintype Y] [Fintype Y']
  [Fintype H] [Fintype H'] h in
private theorem inner_sign {I J : Type} (e : SignedEquiv I J) (i : I) (v w : Amb n) :
    inner ℝ (e.sign i • v) (e.sign i • w) = inner ℝ v w := by
  simp [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, e.sq]

omit [Fintype Y] [Fintype Y'] [Fintype H] [Fintype H'] in
theorem fineEnergy (e : E) : D'.F (ee.equiv e) = D.F e := by
  unfold EnergyData.F
  have hx (i : Fin 2) : D'.X (i,ee.equiv e) = ee.sign e • D.X (i,e) := h.X (i,e)
  have hz (i : Fin 2) : D'.zw (.inl (i,ee.equiv e)) =
      ee.sign e • D.zw (.inl (i,e)) := h.zw (.inl (i,e))
  simp only [h.c₀,h.d,h.u,h.grad,h.mask,hx,hz,norm_sign,inner_sign]

omit [Fintype E] [Fintype E'] [Fintype Y] [Fintype Y'] [Fintype H] [Fintype H'] in
theorem B (Y : Y) : D'.B (ey Y) = D.B Y := by
  have hz : D'.zw (.inr (ey Y)) = (1 : ℝ) • D.zw (.inr Y) := h.zw (.inr Y)
  simp [EnergyData.B, h.obs, hz]

omit [Fintype E] [Fintype E'] [Fintype F] [Fintype F'] [Fintype Y] [Fintype Y']
  [Fintype H] [Fintype H'] in
theorem C (e : F) : D'.C (ef.equiv e) = D.C e := by
  classical
  simp [EnergyData.C, h.long, h.c₀, h.d, h.u', h.grad', norm_sign]

omit [Fintype E] [Fintype E'] [Fintype Y] [Fintype Y'] [Fintype H] [Fintype H'] in
theorem N (r : H) : D'.N (eh.equiv r) = D.N r := by
  simp [EnergyData.N, h.nzeta, norm_sign]

omit [Fintype F] [Fintype F'] [Fintype Y] [Fintype Y'] [Fintype H] [Fintype H'] in
private theorem isoMT_X (r : Fin 2 × F) :
    (∑ ρ, D'.isoM (.inl ρ) (ef.tag.equiv r) • D'.X ρ) =
      ef.tag.sign r • ∑ ρ, D.isoM (.inl ρ) r • D.X ρ := by
  apply (ef.tag).sum_smul ee.tag (fun r ρ => D.isoM (.inl ρ) r)
    (fun r ρ => D'.isoM (.inl ρ) r) D.X D'.X
  · intro i j
    have he := h.isoM (.inl j) i
    simpa [SignedEquiv.sum, mul_comm (ee.tag.sign j)] using he
  · exact h.X

omit [Fintype E] [Fintype E'] [Fintype F] [Fintype F'] [Fintype H] [Fintype H'] in
private theorem isoMT_obs (r : Fin 2 × F) :
    (∑ Y, D'.isoM (.inr Y) (ef.tag.equiv r) • D'.obs Y) =
      ef.tag.sign r • ∑ Y, D.isoM (.inr Y) r • D.obs Y := by
  apply (ef.tag).sum_smul (SignedEquiv.unsigned ey)
    (fun r Y => D.isoM (.inr Y) r) (fun r Y => D'.isoM (.inr Y) r) D.obs D'.obs
  · intro i j
    have he := h.isoM (.inr j) i
    simpa [SignedEquiv.sum, SignedEquiv.unsigned] using he
  · intro j
    simpa [SignedEquiv.unsigned] using h.obs j

omit [Fintype H] [Fintype H'] in
theorem U (f : F) : D'.U (ef.equiv f) = D.U f := by
  unfold EnergyData.U
  apply Finset.sum_congr rfl
  intro i _
  have hζ : D'.ζ (i,ef.equiv f) = ef.sign f • D.ζ (i,f) := h.zeta (i,f)
  have hX : D'.X' (i,ef.equiv f) = ef.sign f • D.X' (i,f) := h.X' (i,f)
  have h₁ := h.isoMT_X (i,f)
  have h₂ := h.isoMT_obs (i,f)
  change (∑ ρ, D'.isoM (.inl ρ) (i,ef.equiv f) • D'.X ρ) =
    ef.sign f • ∑ ρ, D.isoM (.inl ρ) (i,f) • D.X ρ at h₁
  change (∑ Y, D'.isoM (.inr Y) (i,ef.equiv f) • D'.obs Y) =
    ef.sign f • ∑ Y, D.isoM (.inr Y) (i,f) • D.obs Y at h₂
  rw [hζ,hX,h₁,h₂,← smul_add,← smul_sub,inner_sign]

omit [Fintype H] [Fintype H'] in
private theorem isoMT_zw (r : Fin 2 × F) :
    (∑ ρ, D'.isoM ρ (ef.tag.equiv r) • D'.zw ρ) =
      ef.tag.sign r • ∑ ρ, D.isoM ρ r • D.zw ρ := by
  apply (ef.tag).sum_smul (ee.tag.sum (SignedEquiv.unsigned ey))
    (fun r ρ => D.isoM ρ r) (fun r ρ => D'.isoM ρ r) D.zw D'.zw
  · intro i j
    rw [h.isoM, mul_comm (ef.tag.sign i)]
  · exact h.zw

omit [Fintype E] [Fintype E'] [Fintype Y] [Fintype Y'] in
private theorem isoNT_nzeta (r : Fin 2 × F) :
    (∑ h, D'.isoN h (ef.tag.equiv r) • D'.Nζ h) =
      ef.tag.sign r • ∑ h, D.isoN h r • D.Nζ h := by
  apply (ef.tag).sum_smul eh (fun r j => D.isoN j r) (fun r j => D'.isoN j r) D.Nζ D'.Nζ
  · intro i j
    rw [h.isoN, mul_comm (ef.tag.sign i)]
  · exact h.nzeta

theorem Z (f : F) : D'.Z (ef.equiv f) = D.Z f := by
  unfold EnergyData.Z
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hζ : D'.ζ (i,ef.equiv f) = ef.sign f • D.ζ (i,f) := h.zeta (i,f)
  have h₁ := h.isoMT_zw (i,f)
  have h₂ := h.isoNT_nzeta (i,f)
  change (∑ ρ, D'.isoM ρ (i,ef.equiv f) • D'.zw ρ) =
    ef.sign f • ∑ ρ, D.isoM ρ (i,f) • D.zw ρ at h₁
  change (∑ j, D'.isoN j (i,ef.equiv f) • D'.Nζ j) =
    ef.sign f • ∑ j, D.isoN j (i,f) • D.Nζ j at h₂
  rw [hζ,h₁,h₂,← smul_sub,← smul_sub,inner_sign]

end EnergyRelabel
end Energy

end SigmaModel.ExpSquareSymmetry
