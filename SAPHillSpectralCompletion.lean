<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />

  <title>About | Coherence-Driven</title>

  <link rel="icon" href="Logo/favicon.ico" type="image/x-icon">

  <!-- Elegant serif font -->
  <link href="https://fonts.googleapis.com/css2?family=Cormorant:wght@300;400;500&display=swap" rel="stylesheet">

  <link rel="stylesheet" href="css/style.css">
  <style>
    .about-banner{display:block;width:min(432px,100%);margin:0 auto 22px;text-decoration:none}
    .about-banner img{display:block;width:100%;height:auto;mix-blend-mode:multiply}
    .about-top-back{display:block;max-width:720px;margin:0 auto 34px;text-align:left;color:#65707a;text-decoration:none;font-size:17px}
    .about-top-back:hover{color:#a28750}

    * {
      box-sizing: border-box;
    }

    html, body {
      margin: 0;
      padding: 0;
      min-height: 100%;
      background: transparent;
      color: rgb(18, 31, 48);
      font-family: 'Cormorant', Georgia, 'Times New Roman', serif;
    }

    body {
      display: flex;
      justify-content: center;
    }

    .page {
      width: 100%;
      max-width: 920px;
      min-height: 100vh;
      padding: 52px 28px 66px;
      text-align: center;
    }

    .logo-link {
      display: inline-block;
      text-decoration: none;
    }

    .logo {
      width: min(170px, 45vw);
      height: auto;
      display: block;
      margin: 0 auto 34px;
    }

    .title {
      font-size: clamp(24px, 3.4vw, 36px);
      font-weight: 400;
      letter-spacing: 0.14em;
      text-transform: uppercase;
      line-height: 1.15;
      margin: 0;
      color: rgb(18, 31, 48);
    }

    .title::after {
      content: "";
      display: block;
      width: 92px;
      height: 1px;
      background: rgb(166, 133, 72);
      margin: 18px auto 0;
    }

    .content {
      margin: 46px auto 0;
      max-width: 720px;
      text-align: left;
    }

    .language-block {
      padding: 0;
    }

    .language-label {
      margin-bottom: 18px;
      font-size: 12px;
      font-weight: 400;
      letter-spacing: 0.18em;
      text-transform: uppercase;
      color: rgb(166, 133, 72);
      text-align: center;
    }

    .text {
      font-size: clamp(17px, 1.65vw, 21px);
      font-weight: 300;
      line-height: 1.58;
      letter-spacing: 0.012em;
      color: rgb(18, 31, 48);
    }

    .text p {
      margin: 0 0 23px;
    }

    .divider {
      width: 92px;
      height: 1px;
      background: rgba(166, 133, 72, 0.62);
      margin: 46px auto;
    }

    .back-link {
      display: inline-block;
      margin-top: 38px;
      color: rgb(18, 31, 48);
      font-size: 13px;
      font-weight: 300;
      letter-spacing: 0.14em;
      text-transform: uppercase;
      text-decoration: none;
      border-bottom: 1px solid rgba(166, 133, 72, 0.65);
      padding-bottom: 5px;
      transition: all 0.25s ease;
    }

    .back-link:hover {
      color: rgb(166, 133, 72);
    }

    @media (max-width: 600px) {
      .page {
        padding: 34px 22px 52px;
      }

      .logo {
        width: min(145px, 50vw);
        margin-bottom: 30px;
      }

      .title {
        font-size: clamp(24px, 7vw, 32px);
        letter-spacing: 0.11em;
      }

      .title::after {
        width: 84px;
        margin-top: 16px;
      }

      .content {
        margin-top: 38px;
      }

      .language-label {
        font-size: 11px;
        margin-bottom: 16px;
      }

      .text {
        font-size: 17px;
        line-height: 1.54;
      }

      .text p {
        margin-bottom: 20px;
      }

      .divider {
        width: 84px;
        margin: 40px auto;
      }

      .back-link {
        margin-top: 34px;
        font-size: 13px;
      }
    }
  </style>
</head>

<body class="cd-interior">
  <main class="page">

    <a href="index.html" class="about-banner" aria-label="Back to homepage">
      <img src="banner.png" alt="Coherence-Driven">
    </a>
    <a href="index.html" class="about-top-back">← Back to homepage</a>

    <h1 class="title">About</h1>

    <section class="content">

      <div class="language-block">
        <div class="language-label">
          English
        </div>

        <div class="text">
          <p>
            Coherence-Driven is an independent research approach devoted to the inner structure of complex orders. It examines how meaning, power, knowledge, institutions, technology, law and human self-understanding grow into coherent overall systems, and why such systems become fragile once they can no longer explain, justify and renew their own order.
          </p>

          <p>
            The approach moves freely across historical, philosophical, social and technological fields. It does not primarily ask about isolated phenomena, but about the cohesion of orders, their hidden tensions and the point at which their organising principles no longer correspond to the reality they themselves have produced.
          </p>

          <p>
            At its core, Coherence-Driven is a structural-synthetic method. It is not satisfied with breaking down isolated facts or with partial analyses. It brings different findings, latent contradictions and various levels of order into a coherent whole, so that the deeper patterns become visible through which facts gain meaning within a larger architecture.
          </p>
        </div>
      </div>

      <div class="divider"></div>

      <div class="language-block">
        <div class="language-label">
          Deutsch
        </div>

        <div class="text">
          <p>
            Coherence-Driven ist ein unabhängiger Forschungsansatz, der sich der inneren Struktur komplexer Ordnungen widmet. Er untersucht, wie Sinn, Macht, Wissen, Institutionen, Technik, Recht und menschliches Selbstverständnis zu kohärenten Gesamtsystemen zusammenwachsen und warum solche Systeme fragil werden, sobald sie ihre eigene Ordnung nicht mehr erklären, rechtfertigen und erneuern können.
          </p>

          <p>
            Der Ansatz bewegt sich frei über historische, philosophische, soziale und technologische Felder. Er fragt nicht primär nach einzelnen Phänomenen, sondern nach dem Zusammenhalt von Ordnungen, nach ihren verborgenen Spannungen und nach dem Punkt, an dem die organisierenden Prinzipien nicht mehr mit der von ihnen selbst erzeugten Realität übereinstimmen.
          </p>

          <p>
            Im Kern ist Coherence-Driven eine strukturell-synthetische Methode. Sie begnügt sich nicht mit der Zerlegung isolierter Fakten oder mit partialen Analysen. Sie führt unterschiedliche Befunde, latente Widersprüche und verschiedene Ordnungsebenen zu einem kohärenten Ganzen zusammen, sodass jene tieferen Muster sichtbar werden, durch die Fakten innerhalb einer grösseren Architektur Bedeutung gewinnen.
          </p>
        </div>
      </div>

    </section>

    <a href="index.html" class="back-link">Back to Home</a>

  </main>
</body>
</html>
