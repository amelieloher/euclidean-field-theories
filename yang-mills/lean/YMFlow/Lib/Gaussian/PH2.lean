module

public import YMFlow.M1.Defs.Forms
public import YMFlow.Paper.Defs.S13

/-!
# `𝒦` preserves symmetric matrices; the flat Hessian is symmetric (from x.gaussianenergy)

From the proof of x.gaussianenergy (M4–M6, `YMFlow.M456.Proofs.GaussianEnergy`, files `Contract.lean`,
`Energy.lean`, `Flat.lean`), used also for l.quadapprox: the two halves `kq`, `qk` of `𝒦𝔮 = K𝔮 + 𝔮K`,
`calK_symm` (`K` and `𝔮` symmetric ⇒ `𝒦𝔮` symmetric) and `flat_symm` (`flatHess p` is symmetric).
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Gaussian

open YMFlow

variable {N : ℕ}

/-- `(K𝔮)(x,y) = Σ_f K(x₁,f)𝔮((f,x₂),y)`, the first half of `calK`. -/
def kq (K : Kern) (q : LMat N) : LMat N := fun x y => ∑' f, K x.1 f * q (f, x.2) y

/-- `(𝔮K)(x,y) = Σ_f 𝔮(x,(f,y₂))K(f,y₁)`, the second half of `calK`. -/
def qk (K : Kern) (q : LMat N) : LMat N := fun x y => ∑' f, q x (f, y.2) * K f y.1

theorem calK_eq_add (K : Kern) (q : LMat N) (x y : Link ℤ × LieIdx N) :
    calK K q x y = kq K q x y + qk K q x y := rfl

theorem calK_symm {K : Kern} (hKs : K.IsSymm) {q : LMat N} (hs : q.IsSymm) : (calK K q).IsSymm := by
  intro x y
  rw [calK_eq_add, calK_eq_add, add_comm]
  unfold kq qk
  congr 1
  · exact tsum_congr fun f => by rw [hs, hKs, mul_comm]
  · exact tsum_congr fun f => by rw [hs, hKs, mul_comm]

theorem flat_symm (p : Plaq ℤ) : (flatHess (N := N) p).IsSymm := by
  intro x y
  unfold flatHess
  by_cases h : x.2 = y.2
  · rw [if_pos h, if_pos h.symm, mul_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]

end YMFlow.Lib.Gaussian
