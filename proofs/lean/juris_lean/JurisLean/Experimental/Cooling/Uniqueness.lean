import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/- M139. Real-axis uniqueness for the same constant coefficient. Both
   functions must solve the ODE at every point, not only between jumps.
   Environmental forcing cancels, even when shared forcing varies with time. -/
namespace JurisLean.Experimental.Cooling

theorem solution_unique_forcing (k : ℝ) (env f g : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (k * (env x - f x)) x)
    (hg : ∀ x, HasDerivAt g (k * (env x - g x)) x)
    (h0 : f 0 = g 0) : ∀ t : ℝ, f t = g t := by
  let F := fun t : ℝ => Real.exp (k * t) * (f t - g t)
  have hF : ∀ x : ℝ, HasDerivAt F 0 x := by
    intro x
    have d : HasDerivAt (fun s : ℝ => k * s) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have e : HasDerivAt (fun s : ℝ => Real.exp (k * s)) (Real.exp (k * x) * k) x :=
      (Real.hasDerivAt_exp (k * x)).comp x d
    have v : HasDerivAt (fun s : ℝ => f s - g s)
        (k * (env x - f x) - k * (env x - g x)) x := (hf x).sub (hg x)
    have h := e.mul v
    have cancel : Real.exp (k * x) * k * (f x - g x) +
        Real.exp (k * x) * (k * (env x - f x) - k * (env x - g x)) = 0 := by ring
    rw [cancel] at h
    exact h
  intro t
  have hz : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun x => (hF x).differentiableAt)
      (fun x => (hF x).deriv) t 0
  have z : Real.exp (k * t) * (f t - g t) = 0 := by
    change F t = 0
    rw [hz]
    simp [F, h0]
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (Real.exp_pos _).ne')

theorem solution_unique_all (k env : ℝ) (f g : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (k * (env - f x)) x)
    (hg : ∀ x, HasDerivAt g (k * (env - g x)) x)
    (h0 : f 0 = g 0) : ∀ t : ℝ, f t = g t :=
  solution_unique_forcing k (fun _ => env) f g hf hg h0

#print axioms solution_unique_forcing
#print axioms solution_unique_all
end JurisLean.Experimental.Cooling
